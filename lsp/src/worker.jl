# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

mutable struct Loaded
    path::String
    digest::UInt64
    name::String
    mod::Union{Nothing,Module}
    ctx::Any
    program::Union{Nothing,String}
    result::Dict{String,Any}
end

const LOADED = Dict{String,Loaded}()

const PROGRESS = Ref{Any}((message, percentage; partial = nothing) -> nothing)

progress(message, percentage; partial = nothing) = PROGRESS[](message, percentage; partial)

const PROGRAM_PREFIX = r"\bMain\.Program\.|\bProgram\."

clean_type(T) = replace(string(T), PROGRAM_PREFIX => "")

function load_text(path::String, text::String)
    mod = Module(:Program)
    Core.eval(mod, :(using Base))
    Core.eval(mod, :(using $(fullname(VJL)...): @requires, @ensures, @invariant, @decreases, @modifies, @spec, @library,
                     @model, @instance, VjlReal, closedinterval))
    Core.eval(mod, :(include(p) = Base.include($mod, p)))
    task_local_storage(:SOURCE_PATH, path) do
        Base.include_string(mod, text, path)
    end
    return mod
end

function diagnostic(kind, message; line = nothing, func = nothing, clause = nothing)
    return Dict{String,Any}("kind" => kind, "message" => message, "line" => line, "function" => func, "clause" => clause)
end

function load_failure(e, path)
    line = nothing
    cause = e
    while cause isa LoadError
        line === nothing && cause.file == path && (line = cause.line)
        cause = cause.error
    end
    cause isa VJL.Unsupported && return diagnostic("unsupported", cause.msg; line)
    return diagnostic("load", "the program raised an error while loading:\n" * sprint(showerror, cause); line)
end

function program_functions(mod::Module)
    found = Method[]
    for name in names(mod; all = true)
        isdefined(mod, name) || continue
        f = getglobal(mod, name)
        f isa Function && parentmodule(f) === mod || continue
        startswith(string(name), '#') && continue
        for m in methods(f)
            parentmodule(m) === mod && push!(found, m)
        end
    end
    return sort!(unique!(found); by = m -> (m.line, string(m.name)))
end

concrete_signature(sig) = sig isa DataType && all(T -> T isa Type && (isconcretetype(T) || T <: Type), sig.parameters)

widened(T) = Core.Compiler.widenconst(T)

function argument_type(ci, x)
    x isa Core.SSAValue && return widened(ci.ssavaluetypes[x.id])
    x isa Core.SlotNumber && return widened(ci.slottypes[x.id])
    x isa Core.Argument && return widened(ci.slottypes[x.n])
    x isa GlobalRef && return isdefined(x.mod, x.name) ? Core.Typeof(getglobal(x.mod, x.name)) : Any
    x isa QuoteNode && return Core.Typeof(x.value)
    return Core.Typeof(x)
end

function callee_value(ci, f)
    if f isa GlobalRef
        isdefined(f.mod, f.name) || return nothing
        return Some(getglobal(f.mod, f.name))
    elseif f isa Core.SSAValue
        T = ci.ssavaluetypes[f.id]
        T isa Core.Const && return Some(T.val)
    end
    return nothing
end

function method_location(m::Method)
    file = string(m.file)
    path = isabspath(file) ? file : something(Base.find_source_file(file), file)
    return path, Int(m.line)
end

function typed_method(sig, path)
    ci, rettype = only(Base.code_typed_by_type(sig; optimize = false, debuginfo = :source))
    m = which(sig)
    lines = [max(0, Int(Base.IRShow.getdebugidx(ci.debuginfo, i)[1])) for i in eachindex(ci.code)]
    slots = Dict{String,Any}[]
    for (k, name) in enumerate(ci.slotnames)
        s = string(name)
        (k == 1 || isempty(s) || startswith(s, '#')) && continue
        push!(slots, Dict{String,Any}("name" => s, "type" => clean_type(widened(ci.slottypes[k])), "argument" => k <= m.nargs))
    end
    assignments = Dict{String,Any}[]
    calls = Dict{String,Any}[]
    for (i, st) in enumerate(ci.code)
        line = lines[i]
        if Meta.isexpr(st, :(=)) && st.args[1] isa Core.SlotNumber
            name = string(ci.slotnames[st.args[1].id])
            startswith(name, '#') && continue
            push!(assignments, Dict{String,Any}("line" => line, "name" => name,
                                                "type" => clean_type(argument_type(ci, st.args[2]))))
        elseif Meta.isexpr(st, :call) && !isempty(st.args)
            f = callee_value(ci, st.args[1])
            f === nothing && continue
            fv = something(f)
            fv isa Union{Function,Type} || continue
            fv isa Function && parentmodule(fv) === VJL && continue
            name = fv isa Function ? string(nameof(fv)) : clean_type(fv)
            entry = Dict{String,Any}("line" => line, "name" => name, "type" => clean_type(widened(ci.ssavaluetypes[i])),
                                     "arguments" => [clean_type(argument_type(ci, a)) for a in st.args[2:end]])
            try
                target = which(Tuple{Core.Typeof(fv), (argument_type(ci, a) for a in st.args[2:end])...})
                file, tline = method_location(target)
                entry["target"] = Dict{String,Any}("file" => file, "line" => tline, "method" => clean_type(target.sig))
            catch
            end
            push!(calls, entry)
        end
    end
    file, line = method_location(m)
    return Dict{String,Any}("name" => string(m.name), "signature" => clean_type(VJL.sig_string(sig)), "file" => file,
                            "line" => line, "result" => clean_type(widened(rettype)), "slots" => slots,
                            "assignments" => assignments, "calls" => calls)
end

function typed_methods(mod::Module, ctx, path)
    sigs = Any[]
    for m in program_functions(mod)
        concrete_signature(m.sig) && push!(sigs, m.sig)
    end
    if ctx !== nothing
        for fn in ctx.fns
            fn.user && !(fn.sig in sigs) && push!(sigs, fn.sig)
        end
    end
    for (sig, _) in (ctx === nothing ? Dict{DataType,Method}() : ctx.instances)
        sig in sigs || push!(sigs, sig)
    end
    out = Dict{String,Any}[]
    for sig in sigs[1:min(end, 400)]
        try
            push!(out, typed_method(sig, path))
        catch
        end
    end
    return out
end

function documentation(mod::Module)
    docs = Dict{String,Any}()
    for (binding, multidoc) in Base.Docs.meta(mod)
        texts = String[]
        for (_, d) in multidoc.docs
            push!(texts, join((string(t) for t in d.text), ""))
        end
        docs[string(binding.var)] = join(texts, "\n\n")
    end
    return docs
end

const DECLARATION = r"^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable)\s+)*(def|theorem|abbrev|example|instance|structure)\s+(\S+)"

function declarations(program::String)
    decls = Tuple{String,String}[]
    current = nothing
    buffer = String[]
    flush!() = current === nothing || (push!(decls, (current, rstrip(join(buffer, "\n")))); current = nothing; empty!(buffer))
    for line in split(program, '\n')
        m = match(DECLARATION, line)
        if m !== nothing
            flush!()
            current = m[1] == "example" ? "example" : String(m[2])
            push!(buffer, line)
        elseif startswith(line, "end ") || startswith(line, "namespace ") || startswith(line, "attribute ") ||
               startswith(line, "import ") || startswith(line, "set_option ") || startswith(line, "open ")
            flush!()
        elseif current !== nothing
            push!(buffer, line)
        end
    end
    flush!()
    return decls
end

function matching_paren(s::AbstractString, i::Int)
    depth = 0
    j = i
    while j <= ncodeunits(s)
        c = codeunit(s, j)
        if c == UInt8('(')
            depth += 1
        elseif c == UInt8(')')
            depth -= 1
            depth == 0 && return j
        end
        j += 1
    end
    return nothing
end

function skip_blank(s, i)
    while i <= ncodeunits(s) && codeunit(s, i) in (0x20, 0x0a)
        i += 1
    end
    return i
end

function readable_contract(text::String)
    key = "(Vjl.Contract.present "
    while (k = findfirst(key, text)) !== nothing
        start = first(k)
        stop = matching_paren(text, start)
        stop === nothing && return text
        i = skip_blank(text, last(k) + 1)
        a = matching_paren(text, i)
        a === nothing && return text
        j = skip_blank(text, a + 1)
        b = matching_paren(text, j)
        b === nothing && return text
        text = text[1:start-1] * text[j:b] * text[stop+1:end]
    end
    k = findfirst(" :=\n", text)
    k === nothing && return text
    body = String(strip(text[last(k)+1:end]))
    while startswith(body, "(") && matching_paren(body, 1) == ncodeunits(body)
        body = String(strip(body[2:prevind(body, lastindex(body))]))
    end
    return text[1:last(k)] * "  " * body
end

function fragments(program::String, prefixes; exact = String[])
    out = String[]
    for (name, text) in declarations(program)
        name in exact || any(p -> startswith(name, p), prefixes) || continue
        any(s -> endswith(name, s), (".step", ".measure", ".meaning", ".step_eq", ".evaluation", ".hint", ".witness", ".default", ".signature")) && continue
        push!(out, readable_contract(text))
    end
    return out
end

function loop_defaults(program::String)
    out = Dict{String,Any}()
    for m in eachmatch(r"def (\S+)\.default : String := r#\"(.*?)\"#"s, program)
        out[m[1]] = m[2]
    end
    return out
end

function declarations(mod::Module, ctx)
    ctx === nothing || return (specs = VJL.module_specs(ctx, mod), library = ctx.library)
    return try
        Base.invokelatest(VJL.read_contracts, mod, m -> m === mod)
    catch e
        e isa VJL.Unsupported || rethrow()
        VJL.ModuleContracts()
    end
end

function contract_markers(m::Method)
    src = Base.uncompressed_ast(m)
    found = Dict{String,Vector{Any}}("requires" => Any[], "ensures" => Any[])
    for st in src.code
        Meta.isexpr(st, :call) && length(st.args) == 2 || continue
        f = st.args[1]
        f isa Core.SSAValue && (f = src.code[f.id])
        f isa GlobalRef && f.mod === VJL.VJLContracts && f.name in (:requires, :ensures) || continue
        a = st.args[2]
        a isa QuoteNode && (a = a.value)
        a isa VJL.Annotation && push!(found[string(f.name)], a.expression)
    end
    return found
end

function function_summary(ctx, fn, program, path)
    m = which(fn.sig)
    T = fn.sig.parameters[1]
    julia = T <: Function && Base.issingletontype(T) ? string(nameof(T.instance)) : clean_type(T)
    file, line = method_location(m)
    loops = [Dict{String,Any}("name" => "$(fn.name).loop$k", "line" => h.line) for (k, h) in enumerate(fn.heads)]
    lean = program === nothing ? String[] :
           fragments(program, ["$(fn.name).requires", "$(fn.name).Defined", "$(fn.name).ensures", "$(fn.name).spec",
                               "$(fn.name).Claim", "$(fn.name).Satisfiable"])
    return Dict{String,Any}("name" => fn.name, "julia" => julia, "signature" => clean_type(VJL.sig_string(fn.sig)),
                            "file" => file, "line" => line, "contract" => VJL.hascontract(fn), "user" => fn.user,
                            "loops" => loops, "requires" => [string(VJL.strip_lines(e)) for e in fn.requires],
                            "ensures" => [string(VJL.strip_lines(e)) for e in fn.ensures],
                            "modifies" => [string(fn.ci.slotnames[s]) for s in fn.modifies],
                            "callees" => [ctx.fns[c+1].name for c in fn.callees], "lean" => lean)
end

function spec_summary(spec, program, path)
    file, line = method_location(spec.method)
    lean = program === nothing ? String[] : fragments(program, ["Specs.$(spec.name)."]; exact = ["Specs.$(spec.name)"])
    return Dict{String,Any}("name" => string(spec.name), "params" => [[string(n), clean_type(T)] for (n, T) in spec.params],
                            "file" => file, "line" => line, "body" => string(VJL.strip_lines(spec.body)), "lean" => lean)
end

function library_summary(spec)
    callee = spec.callee === nothing ? clean_type(spec.self) : string(spec.callee)
    return Dict{String,Any}("name" => replace(callee, PROGRAM_PREFIX => ""), "params" => spec.names,
                            "types" => [clean_type(T) for T in spec.types], "result" => clean_type(spec.result),
                            "requires" => [string(e) for e in spec.requires], "ensures" => [string(e) for e in spec.ensures])
end

function locate_contract_failure(ctx, message)
    for fn in ctx.fns
        VJL.hascontract(fn) || continue
        for (kind, clauses, post) in (("requires", fn.requires, false), ("ensures", fn.ensures, true))
            for (k, clause) in enumerate(clauses)
                failed = try
                    env = VJL.spec_env(ctx, fn; post)
                    VJL.contract_prop(env, clause)
                    false
                catch e
                    e isa VJL.Unsupported || return nothing
                    e.msg == message
                end
                failed && return (julia_name(fn), Dict{String,Any}("kind" => kind, "index" => k))
            end
        end
    end
    return nothing
end

function julia_name(fn)
    T = fn.sig.parameters[1]
    return T <: Function && Base.issingletontype(T) ? string(nameof(T.instance)) : nothing
end

function analyse(path::String, text::String)
    package = package_directory(path)
    digest = package === nothing ? hash(text) : hash(text, package_fingerprint(package))
    cached = get(LOADED, path, nothing)
    cached !== nothing && cached.digest == digest && return cached.result
    name = splitext(basename(path))[1]
    result = Dict{String,Any}("module" => name, "diagnostics" => Any[], "functions" => Any[], "specs" => Any[],
                              "library" => Any[], "methods" => Any[], "docs" => Dict{String,Any}(), "fragments" => Any[],
                              "loops" => Dict{String,Any}(), "proof" => nothing, "compiled" => false, "loaded" => false)
    loaded = Loaded(path, digest, name, nothing, nothing, nothing, result)
    LOADED[path] = loaded
    package === nothing || return analyse_package(package, loaded, text)
    progress("loading the program", 5)
    mod = try
        Base.invokelatest(load_text, path, text)
    catch e
        e isa InterruptException && rethrow()
        push!(result["diagnostics"], load_failure(e, path))
        return result
    end
    loaded.mod = mod
    result["loaded"] = true
    progress("inferring the types", 15)
    early = try
        Base.invokelatest(typed_methods, mod, nothing, path)
    catch e
        e isa InterruptException && rethrow()
        nothing
    end
    early === nothing || progress("translating the contracts to Lean", 35; partial = Dict{String,Any}("methods" => early))
    ctx = nothing
    program = nothing
    try
        VJL.lean_ident(name) == name || VJL.unsupported("the file name `$name` is not a Lean identifier")
        ctx = Base.invokelatest(VJL.compile_module, mod)
        all(a -> VJL.annotation_key(a) in ctx.claimed, VJL.contract_annotations(mod)) ||
            VJL.unsupported("a @requires or @ensures is on a method that is not claimed: a callable struct, a constructor, a method of another module's function, or a function in a submodule")
        progress("generating the Lean module", 70)
        program = Base.invokelatest(VJL.emit, ctx, name)
        result["compiled"] = true
    catch e
        e isa InterruptException && rethrow()
        if e isa VJL.Unsupported
            located = ctx === nothing ? nothing : try
                Base.invokelatest(locate_contract_failure, ctx, e.msg)
            catch
                nothing
            end
            push!(result["diagnostics"], located === nothing ? diagnostic("unsupported", e.msg) :
                                         diagnostic("unsupported", e.msg; func = located[1], clause = located[2]))
        else
            push!(result["diagnostics"], diagnostic("internal", sprint(showerror, e)))
        end
    end
    loaded.ctx = ctx
    loaded.program = program
    progress("summarising the functions", 85)
    try
        result["methods"] = Base.invokelatest(typed_methods, mod, ctx, path)
        result["docs"] = documentation(mod)
        declared = declarations(mod, ctx)
        result["specs"] = [spec_summary(s, program, path) for s in declared.specs]
        result["library"] = [library_summary(s) for s in declared.library]
        if ctx !== nothing
            result["functions"] = [function_summary(ctx, fn, program, path) for fn in ctx.fns if fn.user || VJL.hascontract(fn)]
        end
        if program !== nothing
            result["fragments"] = fragments(program, ["Claims"])
            result["loops"] = loop_defaults(program)
            progress("writing the automatic proof", 92)
            result["proof"] = Base.invokelatest(VJL.automatic_proof, name, ctx)
        end
    catch e
        e isa InterruptException && rethrow()
        push!(result["diagnostics"], diagnostic("internal", "the language server could not summarise the program: " * sprint(showerror, e)))
    end
    return result
end

const LITERAL_TYPES = (Bool, Int8, Int16, Int32, Int64, Int128, UInt8, UInt16, UInt32, UInt64, UInt128, BigInt, Float64)

function literal_ast(x, mod::Module)
    x isa Union{Bool,String} && return x
    x isa Float64 && return x
    x isa Integer && return x
    x === nothing && return :nothing
    if x isa Vector
        E = eltype(x)
        elems = Any[literal_ast(y, mod) for y in x]
        E in LITERAL_TYPES && return Expr(:ref, Symbol(nameof(E)), elems...)
        isempty(elems) && error("an empty $(clean_type(typeof(x))) has no contract literal")
        return Expr(:vect, elems...)
    elseif x isa NamedTuple
        return Expr(:tuple, (Expr(:(=), k, literal_ast(v, mod)) for (k, v) in pairs(x))...)
    elseif x isa Tuple
        return Expr(:tuple, (literal_ast(v, mod) for v in x)...)
    end
    T = typeof(x)
    if isstructtype(T) && !ismutabletype(T) && parentmodule(T) === mod
        return Expr(:call, nameof(T), (literal_ast(getfield(x, i), mod) for i in 1:fieldcount(T))...)
    end
    error("a $(clean_type(T)) has no contract literal")
end

function substitute(ex, values::Dict{Symbol,Any}, olds::Dict{Symbol,Any}, shadow::Set{Symbol} = Set{Symbol}())
    if ex isa Symbol
        return ex in shadow ? ex : get(values, ex, ex)
    elseif ex isa Expr
        if ex.head === :call && length(ex.args) == 2 && ex.args[1] === :old && ex.args[2] isa Symbol && haskey(olds, ex.args[2])
            return olds[ex.args[2]]
        elseif ex.head === :->
            params = ex.args[1]
            names = params isa Symbol ? [params] : Meta.isexpr(params, :tuple) ? [p for p in params.args if p isa Symbol] : Symbol[]
            return Expr(:->, params, substitute(ex.args[2], values, olds, union(shadow, names)))
        elseif ex.head === :generator
            names = Symbol[]
            specs = Any[]
            for s in ex.args[2:end]
                if Meta.isexpr(s, :(=)) && s.args[1] isa Symbol
                    push!(names, s.args[1])
                    push!(specs, Expr(:(=), s.args[1], substitute(s.args[2], values, olds, shadow)))
                else
                    push!(specs, substitute(s, values, olds, shadow))
                end
            end
            return Expr(:generator, substitute(ex.args[1], values, olds, union(shadow, names)), specs...)
        elseif ex.head === :. && length(ex.args) == 2 && ex.args[2] isa QuoteNode
            return Expr(:., substitute(ex.args[1], values, olds, shadow), ex.args[2])
        elseif ex.head === :block
            local_shadow = copy(shadow)
            args = Any[]
            for a in ex.args
                push!(args, substitute(a, values, olds, local_shadow))
                Meta.isexpr(a, :(=)) && a.args[1] isa Symbol && push!(local_shadow, a.args[1])
            end
            return Expr(:block, args...)
        elseif ex.head === :(=) && ex.args[1] isa Symbol
            return Expr(:(=), ex.args[1], substitute(ex.args[2], values, olds, shadow))
        end
        return Expr(ex.head, (substitute(a, values, olds, shadow) for a in ex.args)...)
    end
    return ex
end

function short_error(e)
    text = sprint(showerror, e)
    first_line = split(text, '\n')[1]
    return length(first_line) > 300 ? first_line[1:prevind(first_line, 300)] * "…" : first_line
end

function show_value(v)
    text = replace(repr(v; context = :limit => true), PROGRAM_PREFIX => "")
    return length(text) > 400 ? text[1:prevind(text, 400)] * "…" : text
end

function julia_eval(mod, ast)
    try
        v = Core.eval(mod, ast)
        return Dict{String,Any}("ok" => true, "text" => show_value(v), "type" => clean_type(typeof(v))), v
    catch e
        e isa InterruptException && rethrow()
        return Dict{String,Any}("ok" => false, "text" => "throws " * short_error(e)), nothing
    end
end

mutable struct LeanEval
    lines::Vector{String}
end

function lean_line!(le::LeanEval, syntax::String)
    push!(le.lines, "#eval (Vjl.Contract.Expr.denote $syntax).result")
    return length(le.lines)
end

function lean_term!(le::LeanEval, ctx, ast; condition::Bool)
    ctx === nothing && return Dict{String,Any}("error" => "the program does not compile, so the contract meaning is unavailable")
    try
        env = VJL.SpecEnv(ctx)
        syntax = condition ? VJL.cond(env, ast).syntax : VJL.value(env, ast).syntax
        return Dict{String,Any}("line" => lean_line!(le, syntax))
    catch e
        e isa InterruptException && rethrow()
        return Dict{String,Any}("error" => e isa VJL.Unsupported ? e.msg : short_error(e))
    end
end

has_markers(m::Method) = (found = contract_markers(m); !isempty(found["requires"]) || !isempty(found["ensures"]))

function contract_target(loaded, ast)
    Meta.isexpr(ast, :call) && ast.args[1] isa Symbol || return nothing
    mod = loaded.mod
    isdefined(mod, ast.args[1]) || return nothing
    f = getglobal(mod, ast.args[1])
    f isa Function && parentmodule(f) === mod || return nothing
    any(m -> parentmodule(m) === mod && has_markers(m), methods(f)) || return nothing
    return f
end

function evaluate_value!(le, loaded, ast)
    rows = Dict{String,Any}[]
    julia, v = julia_eval(loaded.mod, ast)
    row = Dict{String,Any}("label" => "value", "julia" => julia)
    lean = Base.invokelatest(lean_term!, le, loaded.ctx, ast; condition = false)
    row["lean"] = lean
    if julia["ok"] && haskey(lean, "line")
        try
            comparison = Expr(:call, :(==), ast, literal_ast(v, loaded.mod))
            same = Base.invokelatest(lean_term!, le, loaded.ctx, comparison; condition = true)
            haskey(same, "line") && (row["compare"] = same["line"])
        catch
        end
    end
    push!(rows, row)
    return Dict{String,Any}("mode" => "value", "rows" => rows)
end

function evaluate_contract!(le, loaded, ast, f)
    mod = loaded.mod
    rows = Dict{String,Any}[]
    argjulia, args = julia_eval(mod, Expr(:tuple, ast.args[2:end]...))
    argjulia["ok"] || return Dict{String,Any}("mode" => "contract", "rows" => [Dict{String,Any}("label" => "arguments", "julia" => argjulia)])
    sig = Tuple{typeof(f), map(Core.Typeof, args)...}
    m = try
        which(sig)
    catch e
        return Dict{String,Any}("mode" => "contract", "rows" => [Dict{String,Any}("label" => "call", "julia" => Dict{String,Any}("ok" => false, "text" => short_error(e)))])
    end
    names = Base.method_argnames(m)[2:end]
    markers = contract_markers(m)
    olds = deepcopy(args)
    current = deepcopy(args)
    outcome = try
        Dict{String,Any}("ok" => true, "value" => Base.invokelatest(f, current...))
    catch e
        e isa InterruptException && rethrow()
        Dict{String,Any}("ok" => false, "text" => "throws " * short_error(e))
    end
    result_row = Dict{String,Any}("label" => "result", "julia" => outcome["ok"] ?
        Dict{String,Any}("ok" => true, "text" => show_value(outcome["value"]), "type" => clean_type(typeof(outcome["value"]))) :
        Dict{String,Any}("ok" => false, "text" => outcome["text"]))
    literal(x) = try
        literal_ast(x, mod)
    catch
        nothing
    end
    entry_values = Dict{Symbol,Any}(n => QuoteNode(o) for (n, o) in zip(names, olds))
    entry_literals = Dict{Symbol,Any}(n => literal(o) for (n, o) in zip(names, olds))
    for (k, clause) in enumerate(markers["requires"])
        row = Dict{String,Any}("label" => "requires $k", "source" => string(VJL.strip_lines(clause)))
        row["julia"], _ = julia_eval(mod, substitute(clause, entry_values, Dict{Symbol,Any}()))
        if any(isnothing, values(entry_literals))
            row["lean"] = Dict{String,Any}("error" => "an argument has no contract literal")
        else
            row["lean"] = Base.invokelatest(lean_term!, le, loaded.ctx, substitute(clause, entry_literals, Dict{Symbol,Any}()); condition = true)
        end
        push!(rows, row)
    end
    push!(rows, result_row)
    if outcome["ok"]
        exit_values = Dict{Symbol,Any}(n => QuoteNode(c) for (n, c) in zip(names, current))
        exit_values[:result] = QuoteNode(outcome["value"])
        exit_literals = Dict{Symbol,Any}(n => literal(c) for (n, c) in zip(names, current))
        exit_literals[:result] = literal(outcome["value"])
        for (k, clause) in enumerate(markers["ensures"])
            row = Dict{String,Any}("label" => "ensures $k", "source" => string(VJL.strip_lines(clause)))
            row["julia"], _ = julia_eval(mod, substitute(clause, exit_values, entry_values))
            if any(isnothing, values(exit_literals)) || any(isnothing, values(entry_literals))
                row["lean"] = Dict{String,Any}("error" => "an argument or the result has no contract literal")
            else
                row["lean"] = Base.invokelatest(lean_term!, le, loaded.ctx, substitute(clause, exit_literals, entry_literals); condition = true)
            end
            push!(rows, row)
        end
    end
    return Dict{String,Any}("mode" => "contract", "function" => string(nameof(f)), "rows" => rows)
end

function evaluate(path::String, text::String, expressions)
    analyse(path, text)
    loaded = LOADED[path]
    haskey(loaded.result, "package") && return package_evaluate(loaded.result["package"], path, expressions)
    return evaluate_loaded(loaded, expressions)
end

function load_reason(loaded)
    diagnostics = loaded.result["diagnostics"]
    isempty(diagnostics) && return "the program does not load"
    text = replace(strip(first(diagnostics)["message"]), r"\s*\n\s*" => " ")
    return length(text) > 300 ? text[1:prevind(text, 300)] * "…" : text
end

function evaluate_loaded(loaded::Loaded, expressions)
    le = LeanEval(String[])
    items = Dict{String,Any}[]
    for expression in expressions
        item = try
            ast = Meta.parse(expression)
            if loaded.mod === nothing
                Dict{String,Any}("mode" => "value", "rows" => [Dict{String,Any}("label" => "value",
                    "julia" => Dict{String,Any}("ok" => false, "text" => load_reason(loaded)))])
            else
                f = contract_target(loaded, ast)
                f === nothing ? evaluate_value!(le, loaded, ast) : evaluate_contract!(le, loaded, ast, f)
            end
        catch e
            e isa InterruptException && rethrow()
            Dict{String,Any}("mode" => "value", "rows" => [Dict{String,Any}("label" => "value",
                "julia" => Dict{String,Any}("ok" => false, "text" => short_error(e)))])
        end
        item["expression"] = expression
        push!(items, item)
    end
    lean_file = nothing
    first_line = 0
    if !isempty(le.lines) && loaded.program !== nothing
        program = loaded.program
        k = findfirst(r"^namespace "m, program)
        header = k === nothing ? "import Vjl\nopen Vjl\n" : program[1:first(k)-1]
        body = header * "namespace $(loaded.name)\n" * join(loaded.ctx.specdef_text) * "\n"
        first_line = count(==('\n'), body) + 1
        lean_file = body * join(le.lines, "\n") * "\nend $(loaded.name)\n"
    end
    return Dict{String,Any}("items" => items, "lean" => lean_file, "first_line" => first_line)
end

function generate(path::String)
    package = package_directory(path)
    package === nothing || return package_generate(package, path)
    target = joinpath(VJL.ROOT, ".lake", "gen", "Gen", splitext(basename(path))[1] * ".lean")
    before = isfile(target) ? read(target, String) : nothing
    written, _ = VJL.generate(path)
    return Dict{String,Any}("path" => written, "changed" => before != read(written, String))
end

function automatic_proof(path::String, text::String)
    analyse(path, text)
    loaded = LOADED[path]
    haskey(loaded.result, "package") && return package_proof(loaded)
    return loaded.result["proof"]
end

function worker_handle(method, params)
    if method == "analyse"
        return analyse(params["path"], params["text"])
    elseif method == "evaluate"
        return evaluate(params["path"], params["text"], params["expressions"])
    elseif method == "generate"
        return generate(params["path"])
    elseif method == "forget"
        delete!(LOADED, params["path"])
        return nothing
    end
    error("unknown worker method $method")
end

function worker_main(socket::String; handle = worker_handle)
    conn = Sockets.connect(socket)
    lock = ReentrantLock()
    while true
        msg = read_message(conn)
        msg === nothing && break
        response = Dict{String,Any}("id" => msg["id"])
        PROGRESS[] = (message, percentage; partial = nothing) -> write_message(conn, lock, Dict{String,Any}("id" => msg["id"],
            "progress" => Dict{String,Any}("message" => message, "percentage" => percentage), "partial" => partial))
        try
            response["result"] = Base.invokelatest(handle, msg["method"], msg["params"])
        catch e
            response["error"] = Dict{String,Any}("code" => -32603, "message" => sprint(showerror, e, catch_backtrace()))
        end
        write_message(conn, lock, response)
    end
    return 0
end
