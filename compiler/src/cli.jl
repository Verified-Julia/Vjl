# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

const ROOT = normpath(joinpath(@__DIR__, "..", ".."))

function load_program(path::String)
    mod = Module(:Program)
    Core.eval(mod, :(using Base))
    Core.eval(mod, :(using $(fullname(VJL)...): @requires, @ensures, @invariant, @decreases, @modifies, @spec, @library, @model, @instance, VjlReal, closedinterval))
    Core.eval(mod, :(include(path) = Base.include($mod, path)))
    try
        Base.include(mod, path)
    catch e
        cause = e
        while cause isa LoadError
            cause = cause.error
        end
        cause isa Unsupported && throw(cause)
        cause isa InterruptException && rethrow()
        throw(Failure("rejected", "the program raised an error while loading:\n" * sprint(showerror, cause)))
    end
    return mod
end

module_name(path::String) = splitext(basename(path))[1]

function compile_file(path::String)
    name = module_name(path)
    lean_ident(name) == name || unsupported("the file name `$name` is not a Lean identifier")
    mod = load_program(abspath(path))
    ctx = Base.invokelatest(compile_module, mod)
    all(a -> annotation_key(a) in ctx.claimed, contract_annotations(mod)) ||
        unsupported("a @requires or @ensures is on a method that is not claimed: a callable struct, a constructor, a method of another module's function, or a function in a submodule")
    return Base.invokelatest(emit, ctx, name), ctx
end

hint_field(name, i) = name * ".2"^(i - 1) * ".1"

function field_term(op::ContractOperation{:proofVariable}, x, T, k, n)
    representation, name = op.operands
    representation.tag in (:tuple, :struct, :mstruct) || unsupported("the proof layer cannot project field $k of `$name`")
    return term(T, :proofVariable, last(representation.parameters)[k], hint_field(name, k))
end

function hint_value(t::ModelType, name)
    if t.tag in (:tuple, :struct, :mstruct)
        parts = String[]
        for (i, field) in enumerate(last(t.parameters))
            slot = hint_field(name, i)
            push!(parts, something(hint_value(field, slot), slot))
        end
        return "(" * join(parts, ", ") * ")"
    elseif t.tag in (:vec, :vecvec, :list)
        element = only(t.parameters)
        t.tag === :vecvec && (element = modeltype(:list, element))
        item = hint_value(element, "cell")
        return isnothing(item) ? nothing : "(List.map (fun cell => $item) $name)"
    elseif t.tag === :element
        return hint_value(last(t.parameters), name)
    elseif t.tag in (:int, :big, :bool, :float, :str, :nothing, :sym)
        return nothing
    end
    unsupported("the proof layer has no contract view of `$name` ($(t.tag))")
end

function value_form(::Val{:proofVariable}, T, representation, name)
    return value_form(Val(:variable), T, something(hint_value(representation, name), name))
end

function proof_variables!(env, fn)
    for vars in (env.vars, env.olds)
        for (sym, t) in vars
            name = t.lean
            name in env.deep && continue
            sym in fn.ci.slotnames || (name *= ".1")
            vars[sym] = term(t.T, :proofVariable, hint_type(env.ctx, t.T), name)
        end
    end
    return env
end

function proof_hint(f, label, hint::ProofAnnotation, diagnostics)
    try
        return f(hint.expression)
    catch e
        e isa Unsupported || rethrow()
        if diagnostics !== nothing
            println(diagnostics, "proof hint: $label at $(hint.source.file):$(hint.source.line) skipped @$(hint.kind) $(hint.expression): ", e.msg)
        end
        return nothing
    end
end

function method_measure(ctx, fn, diagnostics)
    isnothing(fn.decreases) && return nothing
    return proof_hint(fn.name, fn.decreases, diagnostics) do expression
        env = proof_variables!(spec_env(ctx, fn; post = false), fn)
        join(measure_terms(env, expression), ", ")
    end
end

function loop_text(ctx::Context, fn::FnInfo, k::Int, head, diagnostics)
    c = findfirst(cut -> cut.stmt == head.stmt, fn.cuts)
    c === nothing && return nothing
    cut = fn.cuts[c]
    nslots = length(fn.ci.slotnames)
    names, locals = hint_names(fn, head.keep)
    env = SpecEnv(ctx, fn; exact = true)
    add_globals!(env, ctx; post = true)
    T1 = fn.sig.parameters[1]
    for s in (Base.issingletontype(T1) ? (2:fn.nargs) : (1:fn.nargs))
        T = contract_type(fn.sig.parameters[s])
        sym = fn.ci.slotnames[s]
        if fn.assigned[s] == 1
            env.vars[sym] = contract_variable(T, names[s])
            env.olds[sym] = contract_variable(T, s in fn.modifies ? "old_$(names[s])" : names[s])
            nested_view(ctx, fn.sig.parameters[s]) === nothing || push!(env.deep, names[s], "old_$(names[s])")
        elseif head.keep[s]
            env.vars[sym] = contract_variable(T, locals[s-1])
            env.olds[sym] = contract_variable(T, "old_$(names[s])")
        else
            env.olds[sym] = contract_variable(T, names[s])
        end
    end
    for v in sort!(collect(keys(locals)))
        v < nslots && v >= fn.nargs || continue
        env.vars[fn.ci.slotnames[v+1]] = contract_variable(contract_type(slot_type(fn, v)), locals[v])
    end
    for (sym, s) in cut.slots
        v = slotvar(s)
        haskey(locals, v) && (env.vars[sym] = contract_variable(contract_type(slot_type(fn, v)), locals[v]))
    end
    proof_variables!(env, fn)
    facts = String[]
    for loop in fn.loops
        item, state, iter = loop.item - 1, loop.state, loop.iter
        haskey(locals, item) && haskey(locals, state) || continue
        I, S = locals[item], locals[state]
        T = loop.itertype
        if T isa DataType && T <: UnitRange && isfixed(eltype(T))
            push!(facts, "$I = $S")
            if haskey(locals, iter)
                IT = locals[iter]
                push!(facts, "$IT.1 ≤ $I", "$I ≤ $IT.2.1")
                m = stable_math(fn, iter, names)
                if m isa Tuple && m[1] === :unitRange
                    push!(facts, "$IT.1 = $(m[2][1])", "$IT.2.1 = max $(m[2][2]) ($(m[2][1]) - 1)")
                end
            end
        elseif T === Base.OneTo{Int64}
            push!(facts, "$I = $S")
            if haskey(locals, iter)
                IT = locals[iter]
                push!(facts, "1 ≤ $I", "$I ≤ $IT.1")
                m = stable_math(fn, iter, names)
                m isa Tuple && m[1] === :oneTo && push!(facts, "$IT.1 = max $(m[2][1]) 0")
            end
        end
    end
    for v in sort!(collect(keys(locals)))
        v >= fn.nargs || continue
        m = stable_math(fn, v, names)
        m isa String && push!(facts, "$(locals[v]) = $m")
    end
    label = "$(fn.name).loop$k"
    invariant = proof_hint(label, cut.invariant, diagnostics) do expression
        contract_prop(env, expression)
    end
    isnothing(invariant) || push!(facts, invariant)
    text = "vjl_loop $label\n  invariant " * conjoin(facts)
    isnothing(cut.decreases) && return text
    measure = proof_hint(label, cut.decreases, diagnostics) do expression
        join(measure_terms(env, expression), ", ")
    end
    return isnothing(measure) ? text : text * "\n  decreasing " * measure
end

function recursive_fns(ctx::Context)
    components = strong_components([[g + 1 for g in fn.callees] for fn in ctx.fns])
    rec = falses(length(ctx.fns))
    for c in components, f in c
        rec[f] = length(c) > 1 || (f - 1) in ctx.fns[f].callees
    end
    return rec
end

function translate_cuts!(ctx::Context)
    texts = Tuple{String,String}[]
    for fn in ctx.fns
        fn.user || hascontract(fn) || continue
        method_measure(ctx, fn, stderr)
        for (k, head) in enumerate(fn.heads)
            t = loop_text(ctx, fn, k, head, stderr)
            t === nothing || push!(texts, ("$(fn.name).loop$k", t))
        end
    end
    return texts
end

function automatic_proof(name::String, ctx::Context)
    commands = String[]
    rec = recursive_fns(ctx)
    for (i, fn) in enumerate(ctx.fns)
        hascontract(fn) || (fn.user && (rec[i] || !isempty(fn.heads))) || continue
        text = "vjl_spec $(fn.name)"
        measure = method_measure(ctx, fn, nothing)
        isnothing(measure) || (text *= " decreasing " * measure)
        push!(commands, text)
        for (k, head) in enumerate(fn.heads)
            t = loop_text(ctx, fn, k, head, nothing)
            push!(commands, something(t, "vjl_loop $(fn.name).loop$k\n  invariant True"))
        end
    end
    return """
    import Gen.$name
    import Vjl.Proof.Logic.Verify
    open Vjl Vjl.Logic
    set_option maxHeartbeats 2000000
    set_option maxRecDepth 100000
    namespace $name
    $(isempty(ctx.specdefs) ? "" : "open Specs\n")$(join(commands, "\n"))
    vjl_program
    theorem verified : Claims := by
      vjl_verify grind
    end $name
    """
end

struct Failure <: Exception
    kind::String
    msg::String
end

function run_capture(cmd::Cmd)
    out = IOBuffer()
    proc = run(pipeline(ignorestatus(cmd); stdout = out, stderr = out))
    return (proc.termsignal == 0 ? proc.exitcode : 128 + proc.termsignal), String(take!(out))
end

const DYNLIB = joinpath(ROOT, ".lake", "build", "lib", "libvjl_Vjl." * Base.Libc.Libdl.dlext)

dynlib_flags() = isfile(DYNLIB) ? ["--load-dynlib=" * DYNLIB] : String[]

function phase(f, label)
    get(ENV, "VJL_TIMING", "") == "1" || return f()
    start = time_ns()
    try
        return f()
    finally
        println(stderr, "vjl timing  ", round((time_ns() - start) / 1e9; digits = 3), " s  ", label)
    end
end

function lean_environment(spec_imports; editor = false)
    code, out = run_capture(Cmd(`lean --print-prefix`; dir = ROOT))
    code == 0 || throw(Failure("infrastructure-error", "the Lean toolchain is not installed:\n$out"))
    sysroot = String(strip(out))
    identity = editor ? nothing : pinned_lean(sysroot)
    lake = joinpath(sysroot, "bin", "lake")
    code, out = run_capture(addenv(Cmd(`$lake env printenv LEAN_PATH`; dir = ROOT), "LEAN_PATH" => nothing))
    code == 0 || throw(Failure("infrastructure-error", "cannot locate the installed Lean packages:\n$out"))
    roots = [joinpath(sysroot, "lib", "lean")]
    packages = joinpath(ROOT, ".lake", "packages")
    if isdir(packages)
        for path in split(strip(out), ':')
            isempty(path) && continue
            parts = splitpath(relpath(path, realpath(packages)))
            length(parts) == 5 && parts[1] != ".." && parts[2:end] == [".lake", "build", "lib", "lean"] &&
                push!(roots, String(path))
        end
    end
    targets = editor ? ["Vjl", "Vjl:shared", "Vjl.Proof.Logic.Verify", "vjl-export"] : String[]
    for name in sort!(collect(spec_imports))
        any(dir -> isfile(module_file(dir, name, ".olean")), roots) || push!(targets, name)
    end
    if !isempty(targets)
        code, out = run_capture(Cmd(`$lake build $targets`; dir = ROOT))
        code == 0 || throw(Failure("infrastructure-error", "building the requested Lean modules failed:\n$out"))
    end
    editor && pushfirst!(roots, joinpath(ROOT, ".lake", "build", "lib", "lean"))
    return roots, sysroot, identity
end

indented(text) = join(split(rstrip(replace(text, "\r\n" => "\n")), in(('\n', '\r', '\v', '\f', '\u85', '\u2028', '\u2029'))), "\n  ")

function setting(name, default, limit)
    text = get(ENV, name, string(default))
    value = tryparse(Int, text)
    value !== nothing && 0 < value <= limit ||
        throw(Failure("infrastructure-error", "$name must be a whole number from 1 to $limit, not `$text`"))
    return value
end

time_limit() = setting("VJL_TIMEOUT", 600, 10^7)
memory_limit() = setting("VJL_MEMORY", 64, 1 << 20) << 30
stack_limit() = string(setting("VJL_STACK", 256, 1 << 20) << 10)
lean_workers() = string(Sys.CPU_THREADS)

function first_error(out)
    lines = split(out, '\n')
    starts = findall(l -> occursin(r"^\S.*:\d+:\d+: error", l), lines)
    length(starts) <= 1 && return out
    return join(lines[1:starts[2]-1], '\n') * "\n($(length(starts) - 1) later errors omitted)"
end

function check_elaboration(code, out, diagnostic; trusted = false)
    code == 0 && return
    code == 1 && throw(Failure("rejected", "$diagnostic:\n$(trusted ? first_error(out) : out)"))
    code == 124 && throw(Failure("infrastructure-error", "Lean exceeded the time limit:\n$out"))
    throw(Failure("infrastructure-error", "Lean stopped with exit status $code:\n$out"))
end

function sandbox_command(cmd::Vector{String}, leanpath::Vector{String}, sysroot::AbstractString;
                         writable::Union{Nothing,String} = nothing, readable::Vector{String} = String[],
                         case_map::Union{Nothing,String} = nothing)
    bwrap = Sys.which("bwrap")
    bwrap === nothing && throw(Failure("infrastructure-error", "bubblewrap (bwrap) is not installed"))
    args = String[bwrap, "--unshare-all", "--die-with-parent", "--new-session", "--clearenv",
                  "--proc", "/proc", "--dev", "/dev", "--tmpfs", "/tmp"]
    for dir in ("/usr", "/lib", "/lib64", "/bin", "/etc/alternatives")
        ispath(dir) && append!(args, ["--ro-bind", dir, dir])
    end
    for dir in unique([String(sysroot); filter(ispath, leanpath); readable])
        append!(args, ["--ro-bind", realpath(dir), dir])
    end
    writable === nothing || append!(args, ["--bind", writable, writable, "--chdir", writable])
    case_map === nothing || append!(args, ["--bind", case_map, case_map, "--setenv", "VJL_CASE_MAP", case_map])
    append!(args, ["--setenv", "LEAN_PATH", join(leanpath, ':'), "--setenv", "PATH", "/usr/bin:/bin",
                   "--setenv", "LEAN_SYSROOT", String(sysroot), "--setenv", "LEAN_STACK_SIZE_KB", stack_limit(),
                   "--setenv", "LD_LIBRARY_PATH", joinpath(sysroot, "lib", "lean") * ":" * joinpath(sysroot, "lib"),
                   "timeout", "--kill-after=5", string(time_limit()),
                   "prlimit", "--as=$(memory_limit())", "--"])
    return Cmd([args; cmd])
end

sandboxed(cmd, leanpath, sysroot; options...) = run_capture(sandbox_command(cmd, leanpath, sysroot; options...))

function build_program(lean, dir, name, program, leanpath; sysroot = nothing)
    source = module_file(dir, "Gen.$name", ".lean")
    mkpath(dirname(source))
    write(source, program)
    args = ["-j", lean_workers(), "-R", dir, "-o", module_file(dir, "Gen.$name", ".olean"), source]
    isnothing(sysroot) || return sandboxed([lean; args], leanpath, sysroot; writable = dir)
    return run_capture(addenv(`$lean $(dynlib_flags()) $args`, "LEAN_PATH" => join([dir; leanpath], ':')))
end

const TESTED_JULIA = v"1.13.4"

function check_julia_version()
    VERSION == TESTED_JULIA ||
        throw(Failure("infrastructure-error", "a verdict needs Julia $TESTED_JULIA, the version the model was compared with; this is $VERSION"))
end

function verify(source::String, proof::Union{Nothing,String})
    check_julia_version()
    name = module_name(source)
    program, ctx = phase(() -> compile_file(source), "Julia lowering and contract translation")
    check_primitive_sources(ctx)
    verify_program(name, program, ctx, proof)
    return join(unique(sig_string(fn.sig) for fn in ctx.fns if hascontract(fn)), ", "), library_report(ctx)
end

function verify_program(name, program, ctx, proof; local_roots = nothing, imports = ctx.spec_imports,
                        dependencies = Tuple{String,String}[], text = nothing)
    packages, sysroot, identity = phase(() -> lean_environment(imports), "Lean toolchain and packages")
    lean = joinpath(sysroot, "bin", "lean")
    code, out = sandboxed(["true"], packages, sysroot)
    code == 0 || throw(Failure("infrastructure-error", "the sandbox cannot start (see `vjl doctor`):\n$out"))
    mktempdir() do work
        runtime = phase(() -> private_library(work, identity), "source-checked VJL library")
        leanpath = [runtime.library; packages]
        trusted = joinpath(work, "trusted")
        roots = [trusted; leanpath]
        for (dep, source) in [dependencies; (name, program)]
            code, out = phase(() -> build_program(lean, trusted, dep, source, isempty(dependencies) ? leanpath : roots; sysroot),
                              "trusted Gen.$dep")
            check_elaboration(code, out, "the contracts do not elaborate"; trusted = true)
        end
        if text === nothing
            text = proof === nothing ? Base.invokelatest(automatic_proof, name, ctx) : read(proof, String)
        end
        check_proof(work, name, text, proof, roots, sysroot, lean, runtime; local_roots)
    end
end

module_file(root, name, ext) = joinpath(root, split(name, '.')...) * ext

function proof_exporter(lean)
    exe = joinpath(ROOT, ".lake", "build", "bin", "vjl-export")
    isfile(exe) && return [exe], exe
    src = joinpath(ROOT, "lean", "VjlExport.lean")
    return [lean, "--run", src], src
end

function case_map_file()
    path = get(ENV, "VJL_CASE_MAP", "")
    (isempty(path) || isdir(path)) && return nothing
    path = abspath(path)
    isfile(path) || touch(path)
    return path
end

default_proof_roots(proof) =
    isnothing(proof) ? Tuple{String,String}[] : [("", r) for r in unique(realpath.([dirname(abspath(proof)), joinpath(ROOT, "proofs")]))]

function proof_location(proof_roots, dep)
    for (prefix, dir) in proof_roots
        rest = isempty(prefix) ? dep : startswith(dep, prefix * ".") ? dep[length(prefix)+2:end] : nothing
        rest === nothing && continue
        candidate = module_file(dir, rest, ".lean")
        isfile(candidate) && return dir, candidate
    end
    return nothing
end

function proof_modules(work, text, proof, roots, sysroot, lean; isolated, local_roots = nothing)
    sources = mkpath(joinpath(work, "sources"))
    write(module_file(sources, "Proof", ".lean"), text)
    exporter, exporter_file = proof_exporter(lean)
    modules = String[]
    imports = Dict{String,Vector{String}}()
    origins = isnothing(proof) ? Dict{String,String}() : Dict("Proof" => proof)
    pending = Set{String}()
    proof_roots = something(local_roots, default_proof_roots(proof))
    function visit(name)
        name in modules && return
        name in pending && throw(Failure("rejected", "cyclic local proof import at $name"))
        push!(pending, name)
        src = module_file(sources, name, ".lean")
        if !isempty(proof_roots)
            cmd = [exporter; "--imports"; src]
            code, out = isolated ? sandboxed(cmd, String[], sysroot; readable = [exporter_file, src]) : run_capture(Cmd(cmd))
            code == 0 || throw(Failure("rejected", "cannot read the imports of $name:\n$out"))
            imports[name] = String[]
            for dep in split(out, '\n'; keepempty = false)
                occursin(r"^[\p{L}\p{N}_']+(?:\.[\p{L}\p{N}_']+)*$", dep) || continue
                push!(imports[name], dep)
                dep in modules && continue
                dep in pending && throw(Failure("rejected", "cyclic local proof import at $dep"))
                location = proof_location(proof_roots, dep)
                isnothing(location) && continue
                root, candidate = location
                first(splitpath(relpath(realpath(candidate), root))) == ".." &&
                    throw(Failure("rejected", "local proof module $dep is outside $root"))
                any(dir -> isfile(module_file(dir, dep, ".olean")), roots) &&
                    throw(Failure("rejected", "local proof module $dep conflicts with an installed module"))
                target = module_file(sources, dep, ".lean")
                mkpath(dirname(target))
                write(target, read(candidate))
                origins[dep] = candidate
                visit(String(dep))
            end
        end
        delete!(pending, name)
        push!(modules, name)
    end
    phase(() -> visit("Proof"), "proof imports")
    return sources, modules, imports, origins
end

function compile_proof(work, text, proof, roots, sysroot, lean; use_native = true, local_roots = nothing)
    sources, modules, _, origins = proof_modules(work, text, proof, roots, sysroot, lean; isolated = true, local_roots)
    objects = mkpath(joinpath(work, "untrusted"))
    for name in modules
        mkpath(dirname(module_file(objects, name, ".olean")))
    end
    exporter, exporter_file = proof_exporter(lean)
    path = [roots; objects]
    native = use_native && isfile(DYNLIB)
    flags = [native ? ["--load-dynlib=" * DYNLIB] : String[]; "--skip-kernel"]
    cmd = [exporter; "--elaborate"; flags; sources; objects; modules]
    readable = native ? [exporter_file, sources, DYNLIB] : [exporter_file, sources]
    code, out = phase(() -> sandboxed(cmd, path, sysroot; writable = objects, readable), "proof modules")
    if code != 0
        tail = code in (1, 124) ? "" : "\nThe output of Lean ended with:\n" * join(last(split(rstrip(out), '\n'), 20), '\n')
        out = report_text(out, sources, modules, origins) * tail
    end
    check_elaboration(code, out, "the proof does not compile")
    return objects, modules[1:end-1]
end

function check_proof(work, name, text, proof, roots, sysroot, lean, runtime; local_roots = nothing)
    objects, helpers = compile_proof(work, text, proof, roots, sysroot, lean; use_native = runtime.cached, local_roots)
    exporter, exporter_file = proof_exporter(lean)
    exported = joinpath(objects, "Proof.export")
    code, out = phase("proof export") do
        sandboxed([exporter; joinpath(objects, "Proof.olean"); exported; helpers], roots, sysroot; writable = objects, readable = [exporter_file])
    end
    code in (124, 137) && throw(Failure("infrastructure-error", "the proof exceeded the time limit"))
    code == 0 || throw(Failure("rejected", "the proof cannot be exported:\n$out"))
    isfile(exported) && !islink(exported) || throw(Failure("rejected", "the proof cannot be exported"))
    code, out = phase("kernel replay") do
        sandboxed([runtime.checker, exported, name, runtime.modules], roots, sysroot;
                  readable = [exported, runtime.checker, runtime.modules])
    end
    code == 0 && strip(out) == "verified" && return
    code == 1 && throw(Failure("rejected", replace(strip(out), r"^rejected: " => "")))
    throw(Failure("infrastructure-error", "the checker failed:\n$out"))
end

function generate(source::String)
    program, ctx = compile_file(source)
    return write_generated(module_name(source), program), ctx
end

editor_library() = joinpath(ROOT, ".lake", "editor")

function write_generated(name, program)
    path = module_file(joinpath(ROOT, ".lake", "gen"), "Gen.$name", ".lean")
    try
        mkpath(dirname(path))
        (isfile(path) && read(path, String) == program) || write(path, program)
    catch e
        e isa Base.IOError || e isa SystemError || rethrow()
        throw(Failure("infrastructure-error", "$(dirname(path)) is not writable: `vjl gen` is for a checkout opened in an editor"))
    end
    return path
end

const USAGE = """
usage: vjl emit PROGRAM.jl             print the generated Lean module
       vjl primitives PROGRAM.jl       print resolved primitive calls and Julia source evidence
       vjl gen PROGRAM.jl              write it to .lake/gen/Gen/, for editing proofs
       vjl proof PROGRAM.jl            print the automatic proof, a start for a proof file
       vjl check PROGRAM.jl [PROOF.lean] [--module M] [--all]
                                       elaborate a proof, or its module M, against cached builds
                                       of the rest, and show the first error of each goal
       vjl verify PROGRAM.jl [PROOF.lean]  the verdict; without a proof, the automatic one
       vjl verify --package DIR [--file F]... [--no-cache]
                                       verify every file of a package that has contracts, from the
                                       package's own environment; --file limits it to some files
       vjl emit|proof|gen --package DIR [FILE]   the same for one source file of a package;
                                       `proof --write` writes skeletons for files without a proof
       vjl check --package DIR FILE [--module M] [--all]
       vjl prepare --package DIR FILE.lean
                                       write the generated module of a proof file of vjl/ and build
                                       the modules it imports into .lake/editor, for an editor
       vjl instances --package DIR [--run SCRIPT]
                                       @instance lines for the concrete calls of generic methods with
                                       contracts that the precompile workload (and SCRIPT) make
       vjl init DIR                    add vjl/, the VJLContracts dependency, a test and a CI workflow
       vjl doctor                      check the installation
       vjl --version                   print the versions of VJL and Lean
"""

function main(args::Vector{String})
    "--package" in args && return package_main(args)
    get(args, 1, "") == "init" && return package_main(args)
    try
        if get(args, 1, "") in ("emit", "primitives", "proof", "gen", "check", "verify")
            for path in (args[1] == "check" ? check_files(args[2:end]) : args[2:end])
                isfile(path) || (println(stderr, "vjl: cannot read $path"); return 2)
            end
        end
        if length(args) == 2 && args[1] == "emit"
            print(compile_file(args[2])[1])
            return 0
        elseif length(args) == 2 && args[1] == "primitives"
            _, ctx = compile_file(args[2])
            println("role\tcallee\tprovider\tmethod\tsource\tline\tsha256_or_commit\tsignature\tresult\toperands\toperation")
            foreach(row -> println(join(row, '\t')), primitive_evidence(ctx))
            return 0
        elseif length(args) == 2 && args[1] == "proof"
            _, ctx = compile_file(args[2])
            print(Base.invokelatest(automatic_proof, module_name(args[2]), ctx))
            return 0
        elseif length(args) == 2 && args[1] == "gen"
            println(generate(args[2])[1])
            return 0
        elseif length(args) >= 2 && args[1] == "check" && !isnothing(check_arguments(args[2:end]))
            source, proof, target, everything = check_arguments(args[2:end])
            return check(source, proof; target, all = everything)
        elseif length(args) in (2, 3) && args[1] == "verify"
            claims, assumed = verify(args[2], get(args, 3, nothing))
            println("verified: ", claims)
            foreach(println, assumed)
            return 0
        end
        print(stderr, USAGE)
        return 2
    catch e
        io = get(args, 1, "") in ("check", "verify") ? stdout : stderr
        if e isa Unsupported
            println(io, "rejected: compile-error: ", indented(e.msg))
            return 1
        elseif e isa Failure
            println(io, e.kind, ": ", indented(e.msg))
            return e.kind == "rejected" ? 1 : 2
        end
        e isa InterruptException && rethrow()
        println(io, "infrastructure-error: ", indented("unexpected error, no verdict:\n" * sprint(showerror, e, catch_backtrace())))
        return 2
    end
end
