# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

using VJL

const ROOT = normpath(joinpath(@__DIR__, ".."))

dictionary_rows(x) = Tuple((k, x[k]) for k in sort!(collect(keys(x))))

function render(ctx, x, seen)
    x === nothing && return "nothing"
    x isa Bool && return string(x)
    VJL.isfixed(typeof(x)) && return VJL.INT_TYPES[typeof(x)] * ":" * string(x)
    x isa BigInt && return "big:" * string(x)
    x isa Float64 && return isnan(x) ? "NaN" : "f" * string(reinterpret(UInt64, x))
    x isa String && return "s[" * join((string(Int(b)) for b in codeunits(x)), ", ") * "]"
    x isa Tuple && return "(" * join((render(ctx, y, seen) for y in x), ", ") * ")"
    T = typeof(x)
    prefix = ""
    if ismutabletype(T)
        haskey(seen, x) && return "&$(seen[x])"
        seen[x] = length(seen)
        prefix = "&$(seen[x])"
    end
    if VJL.dict_type(T)
        return prefix * "#$(VJL.struct_tag!(ctx, T)){$(render(ctx, dictionary_rows(x), seen))}"
    elseif VJL.matrix_type(T)
        return prefix * "matrix($(size(x, 1)), $(size(x, 2)))[" *
               join((render(ctx, e, seen) for e in x), ", ") * "]"
    elseif x isa Vector
        es = [isassigned(x, i) ? render(ctx, x[i], seen) : "undef" for i in eachindex(x)]
        return prefix * "[" * join(es, ", ") * "]"
    end
    if isstructtype(T)
        Base.issingletontype(T) && return "sym$(VJL.tag!(ctx, x))"
        fs = [isdefined(x, i) ? render(ctx, getfield(x, i), seen) : "undef" for i in 1:fieldcount(T)]
        return prefix * "#$(VJL.struct_tag!(ctx, T)){" * join(fs, ", ") * "}"
    end
    error("cannot render a $T")
end

function observed(ctx, f, args)
    roots = deepcopy(args)
    seen = IdDict{Any,Int}()
    value, exception = try
        (Base.invokelatest(f, roots...), nothing)
    catch e
        (nothing, nameof(typeof(e)))
    end
    result = exception === nothing ? "ok " * render(ctx, value, seen) : "exc " * string(exception)
    return result * " | " * join((render(ctx, a, seen) for a in roots), "; ")
end

struct InputHeap
    cells::Vector{String}
    objects::IdDict{Any,Int}
    backings::IdDict{Any,Int}
    arrays::Vector{Array}
end

InputHeap() = InputHeap(String[], IdDict{Any,Int}(), IdDict{Any,Int}(), Array[])

struct UnsupportedInputStorage <: Exception
    message::String
end

Base.showerror(io::IO, err::UnsupportedInputStorage) = print(io, "conformance model coverage: ", err.message)

array_memory(a::Array) = getfield(getfield(a, :ref), :mem)

function vector_backing(x::Vector)
    !isempty(x) && VJL.matrix_element(eltype(x)) || return nothing
    memory = array_memory(x)
    return Core.memoryrefoffset(getfield(x, :ref)) == 1 && length(memory) == length(x) ? memory : nothing
end

function storage_overlaps(a::Memory, b::Memory)
    (iszero(sizeof(a)) || iszero(sizeof(b))) && return false
    a === b && return true
    GC.@preserve a b begin
        p, q = UInt(pointer(a)), UInt(pointer(b))
        return p ≤ q ? q - p < sizeof(a) : p - q < sizeof(b)
    end
end

function register_array!(heap::InputHeap, x::Array)
    x isa Vector || VJL.matrix_type(typeof(x)) ||
        throw(UnsupportedInputStorage("no array heap representation for $(typeof(x))"))
    haskey(heap.objects, x) && return
    memory = array_memory(x)
    for y in heap.arrays
        other = array_memory(y)
        storage_overlaps(memory, other) || continue
        memory === other || throw(UnsupportedInputStorage("distinct backing memories have overlapping byte ranges"))
        if x isa Vector && y isa Vector
            throw(UnsupportedInputStorage("distinct vector headers share backing storage"))
        elseif (x isa Vector && vector_backing(x) === nothing) || (y isa Vector && vector_backing(y) === nothing)
            throw(UnsupportedInputStorage("a matrix shares backing storage with a vector that covers only part of it"))
        end
    end
    push!(heap.arrays, x)
end

function input(ctx, x, heap::InputHeap)
    x === nothing && return ".nothing"
    x isa Bool && return "(.bool $x)"
    x isa BigInt && return "(.big ($x))"
    x isa Float64 && return "(.float (Vjl.Binary64.ofBits $(reinterpret(UInt64, x))))"
    x isa String && return "(.str $(VJL.lean_bytes(x)))"
    VJL.isfixed(typeof(x)) && return "(.int .$(VJL.INT_TYPES[typeof(x)]) ($x))"
    x isa Tuple && return "(.tuple [$(join((input(ctx, y, heap) for y in x), ", "))])"
    T = typeof(x)
    Base.issingletontype(T) && return VJL.constval(ctx, x)
    x isa Array && register_array!(heap, x)
    if VJL.matrix_type(T)
        ref = getfield(x, :ref)
        memory = array_memory(x)
        backing = get!(heap.backings, memory) do
            push!(heap.cells, "(.vec [$(join((input(ctx, y, heap) for y in memory), ", "))] $(VJL.array_element_ty(ctx, eltype(x))))")
            length(heap.cells) - 1
        end
        header = get!(heap.objects, x) do
            push!(heap.cells, "(.mut $(VJL.MATRIX_HEADER_TAG) [])")
            length(heap.cells) - 1
        end
        return "(matrixDescriptor $header $backing $(Core.memoryrefoffset(ref) - 1) $(size(x, 1)) $(size(x, 2)))"
    end
    backing = x isa Vector ? vector_backing(x) : nothing
    if backing !== nothing && haskey(heap.backings, backing)
        heap.objects[x] = heap.backings[backing]
        return "(.ref $(heap.objects[x]))"
    end
    slot = if ismutabletype(T)
        haskey(heap.objects, x) && return "(.ref $(heap.objects[x]))"
        heap.objects[x] = length(heap.cells)
        push!(heap.cells, "")
        length(heap.cells)
    else
        nothing
    end
    if VJL.dict_type(T)
        rows = input(ctx, dictionary_rows(x), heap)
        heap.cells[slot] = "(.mut $(VJL.struct_tag!(ctx, T)) [$rows])"
    elseif x isa Vector
        es = [isassigned(x, i) ? input(ctx, x[i], heap) : "Value.undef" for i in eachindex(x)]
        heap.cells[slot] = "(.vec [$(join(es, ", "))] $(VJL.array_element_ty(ctx, eltype(x))))"
        backing === nothing || (heap.backings[backing] = slot - 1)
    else
        fs = [isdefined(x, i) ? input(ctx, getfield(x, i), heap) : "Value.undef" for i in 1:fieldcount(T)]
        tag = VJL.struct_tag!(ctx, T)
        slot === nothing && return "(.struct $tag [$(join(fs, ", "))])"
        heap.cells[slot] = "(.mut $tag [$(join(fs, ", "))])"
    end
    return "(.ref $(slot - 1))"
end

function inputs(ctx, args)
    heap = InputHeap()
    resize!(heap.cells, length(ctx.globals))
    for (i, g) in enumerate(ctx.globals)
        value = input(ctx, Base.invokelatest(getglobal, g.mod, g.name), heap)
        heap.cells[i] = "(.mut $(VJL.GLOBAL_TAG) [$value])"
    end
    return String[input(ctx, a, heap) for a in args], heap.cells
end

function check_storage_gaps(ctx, mod, path)
    isdefined(mod, :STORAGE_GAPS) || return
    gaps = Base.invokelatest(getglobal, mod, :STORAGE_GAPS)
    for (reason, args) in gaps
        try
            inputs(ctx, args)
        catch err
            err isa UnsupportedInputStorage && occursin(reason, err.message) || rethrow()
            continue
        end
        error("$(basename(path)): expected a model-coverage diagnostic for $reason")
    end
    println("conformance/$(basename(path)): $(length(gaps)) unsupported storage layouts diagnosed")
end

const RENDER = """
partial def render (h : Heap) : Value → StateM (List Nat) String
  | .nothing => pure "nothing"
  | .bool b => pure (toString b)
  | .int t v => pure (reprStr t |>.splitOn "." |>.getLast! |>.append (":" ++ toString v))
  | .big v => pure ("big:" ++ toString v)
  | .float f => pure (if f.isNaN then "NaN" else "f" ++ toString f.toBits.toNat)
  | .str s => pure ("s" ++ toString (s.map (·.toNat)))
  | .tuple vs => do return "(" ++ ", ".intercalate (← vs.mapM (render h)) ++ ")"
  | .struct 6 [.ref hd, .ref r, .int .i64 off, .int .i64 rows, .int .i64 cols] => do
    let seen ← get
    if let some k := seen.findIdx? (· == hd) then return "&" ++ toString k
    set (seen ++ [hd])
    let some (.vec es _) := h[r]? | return "dangling matrix"
    let xs := (es.drop off.toNat).take (rows * cols).toNat
    return "&" ++ toString seen.length ++ "matrix(" ++ toString rows ++ ", " ++ toString cols ++ ")[" ++
      ", ".intercalate (← xs.mapM (render h)) ++ "]"
  | .struct tag vs => do return "#" ++ toString tag ++ "{" ++ ", ".intercalate (← vs.mapM (render h)) ++ "}"
  | .sym 0 => pure "undef"
  | .sym tag => pure ("sym" ++ toString tag)
  | .ref r => do
    let seen ← get
    if let some k := seen.findIdx? (· == r) then return "&" ++ toString k
    set (seen ++ [r])
    let label := "&" ++ toString seen.length
    match h[r]? with
    | some (.vec es _) => return label ++ "[" ++ ", ".intercalate (← es.mapM (render h)) ++ "]"
    | some (.mut tag fs) => return label ++ "#" ++ toString tag ++ "{" ++ ", ".intercalate (← fs.mapM (render h)) ++ "}"
    | none => return "dangling"

def runCase (p : Program) (f : Nat) (args : List Value) (h : Heap) : String := Id.run do
  let (result, h', seen) := match call p (fun _ => false) 100000 f args h with
    | .ok v h' => let (v, seen) := (render h' v).run []; ("ok " ++ v, h', seen)
    | .exc kind h' => ("exc " ++ kind, h', [])
    | .exhausted _ h' => ("exhausted", h', [])
    | .err => ("unsupported", h, [])
    | .timeout => ("timeout", h, [])
  return result ++ " | " ++ "; ".intercalate (((args.drop 1).mapM (render h')).run' seen)
"""

const USED = Set{String}()
const PROOF_ONLY = Set(["id"])

function model_primitives()
    inventory = joinpath(@__DIR__, "conformance", "Primitives.lean")
    return setdiff(Set(readlines(Cmd(`lake env lean $inventory`; dir = ROOT))), PROOF_ONLY)
end

function prepare_file(path::String)
    mod = VJL.load_program(path)
    cases = Base.invokelatest(getglobal, mod, :CASES)
    ctx = VJL.Context(mod)
    try
        for (f, args) in cases
            sig = Tuple{typeof(f),map(typeof, args)...}
            try
                Base.invokelatest(VJL.function_id!, VJL.Context(mod), sig)
            catch e
                e isa VJL.Unsupported || rethrow()
            end
        end
    catch e
        e isa VJL.NeedExceptions || rethrow()
        VJL.exception_cell!(mod)
        ctx = Base.invokelatest(VJL.Context, mod; exceptions = true)
    end
    expected = String[]
    io = IOBuffer()
    evals = String[]
    unsupported = 0
    compiled = Any[]

    for (f, args) in cases
        sig = Tuple{typeof(f),map(typeof, args)...}
        id = try
            Base.invokelatest(VJL.function_id!, ctx, sig)
        catch e
            e isa VJL.Unsupported || rethrow()
            println("  $(basename(path)): $f$(args) does not compile: $(e.msg)")
            unsupported += 1
            continue
        end
        push!(compiled, (f, args, id))
    end
    check_storage_gaps(ctx, mod, path)
    checked = Any[]
    for (f, args, id) in compiled
        values, heap = try
            inputs(ctx, args)
        catch err
            err isa UnsupportedInputStorage || rethrow()
            println("  $(basename(path)): $f: $(sprint(showerror, err))")
            unsupported += 1
            continue
        end
        pushfirst!(values, VJL.constval(ctx, f))
        push!(evals, "($id, [$(join(values, ", "))], [$(join(heap, ", "))])")
        push!(expected, observed(ctx, f, args))
        push!(checked, (f, args))
    end
    VJL.name_functions!(ctx)
    println(io, read(joinpath(@__DIR__, "conformance", "Coverage.lean"), String))
    println(io, "open Vjl\nset_option maxRecDepth 100000\n")
    VJL.emit_program(io, ctx)
    println(io, RENDER)
    subject = if isempty(ctx.library)
        "prog"
    else
        oracle = replace(path, r"\.jl$" => ".lean")
        isfile(oracle) || error("the library assumptions in $path need a conformance implementation in $oracle")
        println(io, read(oracle, String))
        "(prog " * join(("testExt$(k-1)" for k in eachindex(ctx.library)), " ") * ")"
    end
    println(io, "#eval IO.println (\"operations \" ++ String.intercalate \",\" (programOperations $subject))")
    for chunk in Iterators.partition(evals, 250)
        println(io, "#eval (do for (f, args, h) in ([", join(chunk, ",\n  "),
                "] : List (Nat × List Value × Heap)) do IO.println (runCase $subject f args h) : IO Unit)")
    end
    return (; path, text = String(take!(io)), expected, checked, unsupported)
end

function lean_output(text)
    mktempdir() do dir
        file = joinpath(dir, "Conformance.lean")
        write(file, text)
        out = IOBuffer()
        run(pipeline(ignorestatus(Cmd(`lake env lean $file`; dir = ROOT)); stdout = out, stderr = out))
        split(strip(String(take!(out))), '\n')
    end
end

function compare(pending, actual)
    (; path, expected, checked, unsupported) = pending
    if !isempty(actual) && startswith(first(actual), "operations ")
        union!(USED, split(chopprefix(popfirst!(actual), "operations "), ','; keepempty = false))
    else
        println("  $(basename(path)): missing primitive coverage from Lean")
        foreach(println, Iterators.take(actual, 10))
        return length(expected) + unsupported, length(expected) + unsupported + 1
    end
    bad = unsupported
    if length(actual) != length(expected)
        println("  $(basename(path)): Lean printed $(length(actual)) results for $(length(expected)) cases")
        foreach(l -> println("    ", l), actual[1:min(end, 10)])
        total = length(expected) + unsupported
        return total, max(total, 1)
    end
    for (k, ((f, args), want, got)) in enumerate(zip(checked, expected, actual))
        rstrip(want) == rstrip(got) && continue
        bad += 1
        bad <= 10 && println("  $(basename(path)) case $k: $f$(args)\n    Julia: $want\n    model: $got")
    end
    return length(expected) + unsupported, bad
end

function main()
    total = failed = 0
    dir = joinpath(@__DIR__, "conformance")
    files = filter(sort(readdir(dir))) do file
        endswith(file, ".jl") && (isempty(ARGS) || any(a -> occursin(a, file), ARGS))
    end
    pending = [prepare_file(joinpath(dir, file)) for file in files]
    jobs = parse(Int, get(ENV, "VJL_JOBS", string(Sys.CPU_THREADS)))
    outputs = asyncmap(p -> lean_output(p.text), pending; ntasks = jobs)
    for (file, p, actual) in zip(files, pending, outputs)
        n, bad = compare(p, actual)
        println("conformance/$file: $(n - bad)/$n agree")
        total += n
        failed += bad
    end
    if isempty(ARGS)
        for p in sort(collect(setdiff(model_primitives(), USED)))
            println("  the model operation PrimTag.$p is in no conformance program")
            failed += 1
        end
    end
    return failed == 0 ? 0 : 1
end

exit(main())
