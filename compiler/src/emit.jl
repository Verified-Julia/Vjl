# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

struct PureView
    head::Symbol
    parameters::Tuple
end

pureview(head::Symbol, parameters...) = PureView(head, parameters)

opaque(v::PureView) =
    v.head === :raw || v.head === :list && opaque(only(v.parameters)) || v.head in (:tuple, :struct) && any(opaque, last(v.parameters))

function lean_type(v::PureView)
    v.head === :scalar && return only(v.parameters).lean
    v.head === :const && return "Unit"
    v.head === :list && return "List $(lean_type_arg(lean_type(only(v.parameters))))"
    v.head in (:tuple, :struct) && return fields_type(last(v.parameters))
    return "Value"
end

function view_term(v::PureView)
    v.head === :scalar && return only(v.parameters).view
    v.head === :const && return "(View.const (.sym $(only(v.parameters))))"
    v.head === :list && return "(View.list $(view_term(only(v.parameters))))"
    v.head === :tuple && return "(View.tuple $(fields_term(only(v.parameters))))"
    v.head === :struct && return "(View.struct $(first(v.parameters)) $(fields_term(last(v.parameters))))"
    return "View.raw"
end

fields_type(fields) = isempty(fields) ? "Unit" : foldr((f, rest) -> "($(lean_type(f)) × $rest)", fields[1:end-1]; init = lean_type(fields[end]))

function fields_term(fields)
    isempty(fields) && return "Fields.nil"
    return foldr((f, rest) -> "(Fields.cons $(view_term(f)) $rest)", fields[1:end-1]; init = "(Fields.one $(view_term(fields[end])))")
end

struct ViewInfo
    kind::Symbol
    type::String
    view::String
    tag::Int
    element::String
    opaque::Bool
    shape::Any
    leaves::Vector{Any}
end

ViewInfo(kind, type, view, tag, element = ".raw"; opaque = false) = ViewInfo(kind, type, view, tag, element, opaque, nothing, Any[])
ViewInfo(p::PureView) = ViewInfo(:pure, lean_type(p), view_term(p), 0; opaque = opaque(p))

struct NestedLeaf
    path::Vector{Int}
    projection::String
    label::String
    view::ViewInfo
    type::Any
end

struct NestedShape
    head::String
    parts::Vector{Any}
end

lean_type_arg(type) = occursin(' ', type) && !startswith(type, "(") ? "($type)" : type

function pure_view(ctx::Context, @nospecialize(T))
    k = modelled(T)
    if k !== nothing
        S = CURRENT_MODELS[][k][2]
        S isa DataType && S <: Vector && return pureview(:list, pure_view(ctx, eltype(S)))
        return pure_view(ctx, S)
    end
    scalar = scalar_type(T)
    scalar === nothing || return pureview(:scalar, scalar)
    T isa DataType && T <: Type && length(T.parameters) == 1 && !(T.parameters[1] isa TypeVar) &&
        return pureview(:const, tag!(ctx, T.parameters[1]))
    T isa DataType && T <: Tuple || !Base.issingletontype(T) || return pureview(:const, tag!(ctx, T.instance))
    if T isa DataType && T <: Tuple && isconcretetype(T)
        return pureview(:tuple, field_views(ctx, T))
    elseif plain_struct(T) && !ismutabletype(T)
        fields = field_views(ctx, T)
        return pureview(:struct, struct_tag!(ctx, T), fields)
    end
    return pureview(:raw)
end

field_views(ctx::Context, T::DataType) = PureView[pure_view(ctx, F) for F in fieldtypes(T)]

const DICT_ENTRIES = "Vjl.IntDict.Entries"

function view_of(ctx::Context, @nospecialize(T))
    modelled(T) === nothing || return ViewInfo(pure_view(ctx, T))
    if dict_type(T)
        entry = pureview(:tuple, [pureview(:scalar, scalar_type(keytype(T))), pureview(:scalar, scalar_type(valtype(T)))])
        return ViewInfo(:mut, DICT_ENTRIES, fields_term([pureview(:list, entry)]), struct_tag!(ctx, T))
    end
    if matrix_type(T)
        p = pure_view(ctx, eltype(T))
        return ViewInfo(:matrix, "(MatrixValue $(lean_type_arg(lean_type(p))))", view_term(p), 0,
                        array_element_ty(ctx, eltype(T)); opaque = opaque(p))
    end
    if T isa DataType && T <: Vector
        element = eltype(T)
        if element isa DataType && element <: Vector
            scalar = eltype(element)
            p = pure_view(ctx, scalar)
            return ViewInfo(:vecvec, "List (List $(lean_type_arg(lean_type(p))))", view_term(p), 0,
                            array_element_ty(ctx, scalar); opaque = opaque(p))
        end
        p = pure_view(ctx, element)
        return ViewInfo(:vec, "List $(lean_type_arg(lean_type(p)))", view_term(p), 0, array_element_ty(ctx, element);
                        opaque = opaque(p))
    elseif plain_struct(T) && ismutabletype(T)
        fields = field_views(ctx, T)
        return ViewInfo(:mut, fields_type(fields), fields_term(fields), struct_tag!(ctx, T); opaque = any(opaque, fields))
    end
    return ViewInfo(pure_view(ctx, T))
end

nested_container(@nospecialize(T)) =
    modelled(T) === nothing && T isa DataType && isconcretetype(T) &&
    ((T <: Tuple && !Base.isvatuple(T)) || (plain_struct(T) && !ismutabletype(T))) &&
    any(F -> (F isa DataType && F <: Vector) || nested_container(F), fieldtypes(T))

field_projection(n, k) = n == 1 ? "" : k < n ? ".2"^(k - 1) * ".1" : ".2"^(n - 1)

function nested_parts(ctx::Context, @nospecialize(T), path, projection, label)
    fs = fieldtypes(T)
    labels = T <: Tuple ? string.(1:length(fs)) :
             [something(lean_ident(string(f)), string(k)) for (k, f) in enumerate(fieldnames(T))]
    types, parts, leaves = String[], Any[], NestedLeaf[]
    for (k, F) in enumerate(fs)
        p, q, l = [path; k], projection * field_projection(length(fs), k), label * "_" * labels[k]
        if F isa DataType && F <: Vector
            v = view_of(ctx, F)
            v.kind in (:vec, :vecvec) && !v.opaque || return nothing
            leaf = NestedLeaf(p, q, l, v, F)
            push!(types, v.type)
            push!(parts, leaf)
            push!(leaves, leaf)
        elseif nested_container(F)
            inner = nested_parts(ctx, F, p, q, l)
            inner === nothing && return nothing
            push!(types, inner[1])
            push!(parts, inner[2])
            append!(leaves, inner[3])
        else
            v = ViewInfo(pure_view(ctx, F))
            v.opaque && return nothing
            leaf = NestedLeaf(p, q, l, v, F)
            push!(types, v.type)
            push!(parts, leaf)
            push!(leaves, leaf)
        end
    end
    type = isempty(types) ? "Unit" : foldr((a, b) -> "($a × $b)", types[1:end-1]; init = types[end])
    head = T <: Tuple ? ".tuple" : ".struct $(struct_tag!(ctx, T))"
    return (type, NestedShape(head, parts), leaves)
end

function nested_view(ctx::Context, @nospecialize(T))
    nested_container(T) || return nothing
    parts = nested_parts(ctx, T, Int[], "", "")
    parts === nothing && return nothing
    type, shape, leaves = parts
    return ViewInfo(:nested, type, "", 0, ".raw", false, shape, leaves)
end

param_view(ctx::Context, @nospecialize(T)) = something(nested_view(ctx, T), view_of(ctx, T))

nested_vectors(v::ViewInfo) = [l for l in v.leaves if l.view.kind !== :pure]
nested_ref(name, l::NestedLeaf) = "$(name)$(l.label)_ref"
nested_rows(name, l::NestedLeaf) = "$(name)$(l.label)_refs"
nested_at(name, l::NestedLeaf) = isempty(l.projection) ? name : "($name)$(l.projection)"

function nested_value(s::NestedShape, name, ref)
    parts = map(s.parts) do p
        p isa NestedShape && return nested_value(p, name, ref)
        p.view.kind === :pure && return "($(p.view.view).enc ($name)$(p.projection))"
        return "(.ref $(nested_ref(ref, p)))"
    end
    return "($(s.head) [$(join(parts, ", "))])"
end

function nested_holds(v::ViewInfo, name, heap; ref = name, rows = name)
    map(v.leaves) do l
        x = nested_at(name, l)
        l.view.kind === :pure && return "$(l.view.view).ok $x"
        r = nested_ref(ref, l)
        l.view.kind === :vec && return "IsVec $heap $r $(l.view.view).enc $(l.view.view).ok $x $(l.view.element)"
        return "IsVecVec $heap $r $(nested_rows(rows, l)) $(l.view.view).enc $(l.view.view).ok $x $(l.view.element)"
    end
end

struct Binder
    name::String
    type::String
end

Base.print(io::IO, b::Binder) = print(io, "(", b.name, " : ", b.type, ")")

nested_ref_binders(v::ViewInfo, name) = [Binder(nested_ref(name, l), "Nat") for l in nested_vectors(v)]
nested_content(v::ViewInfo, name) =
    Binder[[Binder(nested_rows(name, l), "List Nat") for l in nested_vectors(v) if l.view.kind === :vecvec];
           Binder(name, v.type)]

function content(v::ViewInfo, name)
    v.kind === :matrix && return [Binder("$(name)_header", "Nat"), Binder("$(name)_offset", "Int"), Binder(name, v.type)]
    v.kind === :vecvec && return [Binder("$(name)_refs", "List Nat"), Binder(name, v.type)]
    return [Binder(name, v.type)]
end

reference_binder(name) = Binder("$(name)_ref", "Nat")

function value_term(v::ViewInfo, name; ref = name)
    v.kind === :nested && return nested_value(v.shape, name, ref)
    v.kind === :matrix && return "(matrixDescriptor $(name)_header $(name)_ref $(name)_offset $name.rows $name.cols)"
    return v.kind === :pure ? "($(v.view).enc $name)" : "(.ref $(name)_ref)"
end

function holds(v::ViewInfo, name, heap; ref = name)
    v.kind === :matrix && return "IsMatrix $heap $(ref)_header $(ref)_ref $(ref)_offset $(v.view) $name $(v.element)"
    v.kind === :pure && return "$(v.view).ok $name"
    v.kind === :vec && return "IsVec $heap $(ref)_ref $(v.view).enc $(v.view).ok $name $(v.element)"
    v.kind === :vecvec &&
        return "IsVecVec $heap $(ref)_ref $(name)_refs $(v.view).enc $(v.view).ok $name $(v.element)"
    return "IsMut $heap $(ref)_ref $(v.tag) $(v.view) $name"
end

quantify(binders, body) = isempty(binders) ? body : "∃ $(join(binders, " ")), $body"
conj(parts) = isempty(parts) ? "True" : join(parts, " ∧ ")
list(xs) = "[" * join(xs, ", ") * "]"

const RESERVED = Set(["args", "heap", "heap0", "env", "res", "m", "result"])

function contract_binder_name(source, fallback)
    name = something(lean_ident(string(source)), fallback)
    return name in RESERVED ? name * "_" : name
end

function slot_names(fn::FnInfo)
    return [k == 1 ? "self" : contract_binder_name(s, "v$k") for (k, s) in enumerate(fn.ci.slotnames)]
end

global_name(g::GlobalRef, k) = contract_binder_name(g.name, "global$k")
library_names(spec::LibrarySpec) = [contract_binder_name(n, "arg$i") for (i, n) in enumerate(spec.names)]

function add_globals!(env, ctx::Context; post::Bool)
    for (k, g) in enumerate(ctx.globals)
        (haskey(env.statics, g.name) || haskey(env.vars, g.name) || g.name in env.locals) && continue
        isdefined(env.scope, g.name) && Base.binding_module(env.scope, g.name) === g.mod || continue
        B = Core.get_binding_type(g.mod, g.name)
        opaque(pure_view(ctx, B)) && (env.unreadable[g.name] = B; continue)
        name = global_name(g, k)
        T = contract_type(B)
        env.vars[g.name] = contract_variable(T, name)
        env.olds[g.name] = contract_variable(T, post ? "old_$name" : name)
        if typable(T)
            env.typed[name] = T
            env.typed[post ? "old_$name" : name] = T
        end
    end
end

function typed_binder!(env, ctx::Context, names, @nospecialize(J); deep = false)
    T = contract_type(J)
    typable(T) || return
    v = deep ? param_view(ctx, J) : view_of(ctx, J)
    v.kind in (:pure, :vec, :vecvec, :mut, :nested) && !v.opaque || return
    foreach(n -> env.typed[n] = T, names)
end

function global_bindings(ctx::Context, heap; old = nothing)
    binders, conds = Binder[], String[]
    for (k, g) in enumerate(ctx.globals)
        name = global_name(g, k)
        p = pure_view(ctx, Core.get_binding_type(g.mod, g.name))
        type = lean_type(p)
        cell(h, x) = "IsMut $h $(k - 1) $GLOBAL_TAG (Fields.one $(view_term(p))) $x"
        if old !== nothing
            push!(binders, Binder("old_$name", type))
            push!(conds, cell(old, "old_$name"))
        end
        push!(binders, Binder(name, type))
        push!(conds, cell(heap, name))
    end
    return binders, conds
end

global_refs(ctx::Context) = string.(0:length(ctx.globals)-1)

function bind_values(ctx::Context, items; entry = "heap", current = nothing, deep = false)
    binders, values, conds = Binder[], String[], String[]
    for (name, T, modified) in items
        v = deep ? param_view(ctx, T) : view_of(ctx, T)
        if v.kind === :nested
            push!(binders, nested_ref_binders(v, name)...)
            if current !== nothing && modified
                push!(values, value_term(v, "old_$name"; ref = name))
                push!(binders, nested_content(v, "old_$name")..., nested_content(v, name)...)
                push!(conds, nested_holds(v, "old_$name", entry; ref = name)...)
                push!(conds, [c for (l, c) in zip(v.leaves, nested_holds(v, name, current))
                              if l.view.kind !== :pure]...)
                for l in v.leaves
                    l.view.kind === :pure &&
                        push!(conds, "$(nested_at(name, l)) = $(nested_at("old_$name", l))")
                end
            else
                push!(values, value_term(v, name))
                push!(binders, nested_content(v, name)...)
                push!(conds, nested_holds(v, name, entry)...)
                current === nothing || push!(conds, nested_holds(v, name, current)...)
            end
            continue
        end
        push!(values, value_term(v, name))
        if v.kind === :pure
            push!(binders, Binder(name, v.type))
            push!(conds, holds(v, name, entry))
        elseif v.kind === :matrix && current !== nothing && modified
            push!(binders, reference_binder(name), content(v, name)..., Binder("old_$name", v.type))
            push!(conds, holds(v, "old_$name", entry; ref = name), holds(v, name, current),
                  "$name.rows = old_$name.rows", "$name.cols = old_$name.cols",
                  "MatrixFrame $entry $current $(name)_ref $(name)_offset ($name.rows * $name.cols)")
        elseif current === nothing
            push!(binders, reference_binder(name), content(v, name)...)
            push!(conds, holds(v, name, entry))
        elseif modified
            push!(binders, reference_binder(name), content(v, "old_$name")..., content(v, name)...)
            push!(conds, holds(v, "old_$name", entry; ref = name), holds(v, name, current))
        else
            push!(binders, reference_binder(name), content(v, name)...)
            push!(conds, holds(v, name, entry), holds(v, name, current))
        end
    end
    return binders, values, conds
end

function parameters(ctx::Context, fn::FnInfo; entry = "heap", current = nothing)
    names = slot_names(fn)
    T1 = fn.sig.parameters[1]
    slots = Base.issingletontype(T1) ? (2:fn.nargs) : (1:fn.nargs)
    items = [(names[s], fn.sig.parameters[s], s in fn.modifies) for s in slots]
    binders, values, conds = bind_values(ctx, items; entry, current, deep = true)
    Base.issingletontype(T1) &&
        pushfirst!(values, constval(ctx, T1 <: Function ? T1.instance : T1.parameters[1]))
    return (; binders, values, conds, names)
end

function emit_library_spec(io::IO, ctx::Context, k::Int, spec::LibrarySpec)
    types = spec.self === nothing ? spec.types : Any[spec.self; spec.types]
    names = library_names(spec)
    lib = library_proof_name(ctx, k)
    all(m -> m in spec.names, spec.modifies) || unsupported("$lib: @modifies of something other than a parameter")
    modified = [n in spec.modifies for n in spec.names]
    for (i, T) in enumerate(types)
        modified[i] && view_of(ctx, T).kind === :pure &&
            unsupported("$lib: @modifies $(spec.names[i]), a parameter of type $T that holds no mutable storage")
    end
    items = [(n, T, modified[i]) for (i, (n, T)) in enumerate(zip(names, types))]
    env = SpecEnv(ctx; scope = spec.scope, statics = library_statics(spec))
    for (i, (n, T)) in enumerate(zip(names, types))
        env.vars[Symbol(spec.names[i])] = contract_variable(contract_type(T), n)
        env.olds[Symbol(spec.names[i])] = contract_variable(contract_type(T), n)
        typed_binder!(env, ctx, [n, "old_$n"], T)
    end
    haskey(env.vars, :result) &&
        unsupported("$lib: a parameter named `result`, which a contract reads as the returned value")
    binders, values, conds = bind_values(ctx, items)
    distinct!(ctx, lib, binders)
    requires = contract_text(io, env, "$lib.requires", math_binders(ctx, items; post = false), spec.requires)
    pre = quantify(binders, conj(["args = $(list(values))"; typed_contract(conds, requires)]))
    for (i, (n, T)) in enumerate(zip(names, types))
        modified[i] && (env.olds[Symbol(spec.names[i])] = contract_variable(contract_type(T), "old_$n"))
    end
    env.vars[:result] = contract_variable(contract_type(spec.result), "result")
    typed_binder!(env, ctx, ["result"], spec.result)
    binders, values, conds = bind_values(ctx, items; entry = "heap0", current = "heap")
    rv = view_of(ctx, spec.result)
    result_binders = result_binders_of(rv)
    distinct!(ctx, lib, [binders; result_binders])
    distinct!(ctx, lib, [math_binders(ctx, items; post = true); Binder("result", rv.type)])
    mods = list(["$(n)_ref" for (i, n) in enumerate(names) if modified[i]])
    ensures = contract_text(io, env, "$lib.ensures", [math_binders(ctx, items; post = true); Binder("result", rv.type)],
                            spec.ensures)
    post = quantify([binders; result_binders],
        conj(["args = $(list(values))";
              typed_contract([conds; "res = $(value_term(rv, "result"))"; holds(rv, "result", "heap"); "Frame heap0 heap $mods"],
                             ensures)]))
    println(io, "def $lib.spec : FnSpec where")
    println(io, "  pre := fun args heap =>\n    $pre")
    println(io, "  post := fun args heap0 res heap =>\n    $post\n")
    println(io, "def $lib.Realizable : Prop :=\n  ∀ args heap, $lib.spec.pre args heap → ∃ v heap', $lib.spec.post args heap v heap'\n")
    push!(ctx.realize, realize_proof(ctx, k, spec, names, types, env, rv))
end

binder_names(binders) = String[b.name for b in binders]

result_binders_of(rv::ViewInfo) = rv.kind === :pure ? [Binder("result", rv.type)] : [reference_binder("result"); content(rv, "result")]

function distinct!(ctx::Context, what, binders)
    names = binder_names(binders)
    for (i, n) in enumerate(names)
        n in names[1:i-1] &&
            unsupported("$what: the name `$n` stands for two things in the contract (parameters, globals, and the names derived from them, such as `old_x` and `x_ref`, must differ)")
    end
    union!(ctx.binders, names)
    return binders
end

conjuncts(ex) = ex isa Expr && ex.head === :&& ? [conjuncts(ex.args[1]); conjuncts(ex.args[2])] : Any[ex]

function realize_proof(ctx::Context, k, spec::LibrarySpec, names, types, env, rv)
    isempty(spec.modifies) || return "(by vjl_witness)"
    items = [(n, T, false) for (n, T) in zip(names, types)]
    pre_binders, _, _ = bind_values(ctx, items)
    found = nothing
    for e in reduce(vcat, map(conjuncts, spec.ensures); init = Any[])
        if e isa Expr && e.head === :call && e.args[1] === :(==) && e.args[2] === :result &&
           !(:result in free_symbols(e.args[3]))
            found = e.args[3]
            break
        end
    end
    chosen = found === nothing ? "default" : "(" * value(env, found).lean * ")"
    if rv.kind === :pure
        witness = ["($(rv.view).enc $chosen)", "heap"]
        result = [chosen]
    elseif rv.kind === :vec
        witness = ["(.ref heap.length)", "(heap ++ [.vec (($chosen).map $(rv.view).enc) $(rv.element)])"]
        result = ["heap.length", chosen]
    else
        return "(by vjl_witness)"
    end
    pnames = binder_names(pre_binders)
    obtain = isempty(pnames) ? "" : "obtain ⟨$(join([pnames; "hpre"], ", "))⟩ := hpre; "
    return "(by intro args heap hpre; dsimp only [$(library_proof_name(ctx, k)).spec] at hpre ⊢; $(obtain)" *
           "exact ⟨$(join([witness; pnames; result; "by vjl_witness"], ", "))⟩)"
end

function modified_refs(ctx::Context, fn::FnInfo, names)
    refs = String[]
    for s in sort(collect(fn.modifies))
        v = param_view(ctx, fn.sig.parameters[s])
        v.kind === :pure && unsupported("$(fn.name): @modifies $(names[s]), a parameter of type $(fn.sig.parameters[s]) that holds no mutable storage")
        v.kind === :nested ? append!(refs, [nested_ref(names[s], l) for l in nested_vectors(v)]) :
                             push!(refs, "$(names[s])_ref")
    end
    return list([refs; global_refs(ctx)])
end

function spec_env(ctx::Context, fn::FnInfo; post::Bool)
    env = SpecEnv(ctx, fn)
    names = slot_names(fn)
    T1 = fn.sig.parameters[1]
    for s in (Base.issingletontype(T1) ? (2:fn.nargs) : (1:fn.nargs))
        T = contract_type(fn.sig.parameters[s])
        old = post && s in fn.modifies ? "old_$(names[s])" : names[s]
        env.vars[fn.ci.slotnames[s]] = contract_variable(T, names[s])
        env.olds[fn.ci.slotnames[s]] = contract_variable(T, old)
        nested_view(ctx, fn.sig.parameters[s]) === nothing || push!(env.deep, names[s], old)
        typed_binder!(env, ctx, [names[s], old], fn.sig.parameters[s]; deep = true)
    end
    for name in fn.ci.slotnames[fn.nargs+1:end]
        name === :result || startswith(string(name), '#') || isempty(string(name)) || push!(env.locals, name)
    end
    if post
        for s in 1:fn.nargs
            name = fn.ci.slotnames[s]
            name in env.locals && haskey(env.vars, name) && (env.reassigned[name] = env.vars[name])
        end
    end
    add_globals!(env, ctx; post)
    (haskey(env.vars, :result) || haskey(env.statics, :result)) &&
        unsupported("$(fn.name): a parameter or global named `result`, which a contract reads as the returned value")
    if post
        env.vars[:result] = contract_variable(contract_type(fn.rettype), "result")
        typed_binder!(env, ctx, ["result"], fn.rettype)
    end
    return env
end

function math_binders(ctx::Context, items; post::Bool, deep = false)
    binders = Binder[]
    for (name, T, modified) in items
        v = deep ? param_view(ctx, T) : view_of(ctx, T)
        post && modified && v.kind !== :pure && push!(binders, Binder("old_$name", v.type))
        push!(binders, Binder(name, v.type))
    end
    return binders
end

function emit_spec(io::IO, ctx::Context, fn::FnInfo)
    fn.rettype === Union{} && unsupported("$(fn.name): a function with a contract that never returns")
    p = parameters(ctx, fn)
    gb, gc = global_bindings(ctx, "heap")
    env = spec_env(ctx, fn; post = false)
    T1 = fn.sig.parameters[1]
    items = [(p.names[s], fn.sig.parameters[s], s in fn.modifies)
             for s in (Base.issingletontype(T1) ? (2:fn.nargs) : (1:fn.nargs))]
    distinct!(ctx, fn.name, [p.binders; gb])
    mb = [math_binders(ctx, items; post = false, deep = true); gb]
    requires = contract_text(io, env, "$(fn.name).requires", mb, fn.requires)
    pre = quantify([p.binders; gb], conj(["args = $(list(p.values))"; typed_contract([p.conds; gc], requires)]))
    if !isempty(fn.requires)
        whole = foldr((r, acc) -> acc === nothing ? r : Expr(:&&, r, acc), fn.requires; init = nothing)
        empty!(env.used)
        c = in_scope(() -> cond(env, whole), env)
        if c.d == "True"
            typing = typing_hypothesis(env)
            println(io, "example $(join([math_binders(ctx, items; post = false, deep = true); gb], " "))",
                    typing === nothing ? "" : " (typed' : $typing)", " : ",
                    "(Vjl.Contract.Expr.denote $(c.syntax)).defined := by vjl_contract_semantics\n")
        else
            d = if isempty(env.used)
                contract_presentation(c, :d)
            else
                typing = typing_hypothesis(env)
                margs = join(binder_names(mb), " ")
                println(io, "theorem $(fn.name).Defined.agree $(join(mb, " ")) (typed' : $typing) : ",
                        "$(contract_meaning(c, :d)) ↔ $(paren(c.d)) := by\n  vjl_contract_semantics\n")
                "(Vjl.Contract.present $(contract_meaning(c, :d)) $(paren(c.d)) ($(fn.name).Defined.agree $margs (by vjl_typed)))"
            end
            push!(ctx.defined, fn.id)
            hyps = if isempty(env.used) || isempty([p.conds; gc])
                join(map(paren, [p.conds; gc]), " → ") * (isempty([p.conds; gc]) ? "" : " → ")
            else
                "∀ " * join(("(view$(k)' : $c)" for (k, c) in enumerate([p.conds; gc])), " ") * ", "
            end
            println(io, "@[vjl_simp] def $(fn.name).Defined : Prop :=\n  ∀ (heap : Heap) $(join([p.binders; gb], " ")), ",
                    hyps, paren(d), "\n")
        end
    end
    env = spec_env(ctx, fn; post = true)
    gb, gc = global_bindings(ctx, "heap"; old = "heap0")
    q = parameters(ctx, fn; entry = "heap0", current = "heap")
    rv = view_of(ctx, fn.rettype)
    result_binders = result_binders_of(rv)
    distinct!(ctx, fn.name, [q.binders; gb; result_binders])
    distinct!(ctx, fn.name, [math_binders(ctx, items; post = true, deep = true); gb; Binder("result", rv.type)])
    ensures = contract_text(io, env, "$(fn.name).ensures",
                            [math_binders(ctx, items; post = true, deep = true); gb; Binder("result", rv.type)], fn.ensures)
    post = quantify([q.binders; gb; result_binders],
        conj(["args = $(list(q.values))";
              typed_contract([q.conds; gc; "res = $(value_term(rv, "result"))"; holds(rv, "result", "heap");
                              "Frame heap0 heap $(modified_refs(ctx, fn, q.names))"], ensures)]))
    println(io, "def $(fn.name).spec : FnSpec where")
    println(io, "  pre := fun args heap =>\n    $pre")
    println(io, "  post := fun args heap0 res heap =>\n    $post")
end

external_names(ctx::Context) = ["ext$k" for k in 0:length(ctx.library)-1]
external_binder(ctx::Context) = isempty(ctx.library) ? "" : " (" * join(external_names(ctx), " ") * " : Library)"
external_args(ctx::Context) = isempty(ctx.library) ? "" : " " * join(external_names(ctx), " ")

ir_parameter(p::PrimOp) = primitive_ir(p)
ir_parameter(s::Symbol) = "." * string(s)
ir_parameter(t::DataType) = "." * INT_TYPES[t]
ir_parameter(x::Union{Int,Bool}) = string(x)
ir_parameter(::Nothing) = "none"
ir_parameter(s::Some{Int}) = "(some $(something(s)))"
ir_parameter(t::ModelType) = render_type(t)
ir_parameter(s::Some{ModelType}) = "(some $(render_type(something(s))))"
ir_parameter(fields::Tuple) = "[" * join(ir_parameter.(fields), ", ") * "]"

function render_type(t::ModelType)
    if t.tag === :dictionary
        tag, key, value = t.parameters
        return "(.mstruct $tag [.list (.tuple [.int .$(INT_TYPES[key]), .int .$(INT_TYPES[value])])])"
    end
    head = ".$(t.tag)"
    isempty(t.parameters) && return head
    return "($head $(join(ir_parameter.(t.parameters), " ")))"
end

function primitive_ir(p::PrimOp)
    head = "PrimTag.$(p.tag)"
    isempty(p.parameters) && return head
    return "($head $(join(ir_parameter.(p.parameters), " ")))"
end

render_value(x::Literal) = render_value(x.value)
render_value(::Nothing) = ".nothing"
render_value(x::Bool) = "(.bool $x)"
render_value(x::Integer) = "(.int .$(INT_TYPES[typeof(x)]) $(leanint(x)))"
render_value(x::BigInt) = "(.big $(leanint(x)))"
render_value(x::Float64) = "(.float $(float_literal(x)))"
render_value(x::String) = "(.str $(lean_bytes(x)))"
render_value(x::Tuple) = "(.tuple [$(join(render_value.(x), ", "))])"
render_value(x::StructValue) = "(.struct $(x.tag) [$(join(render_value.(x.fields), ", "))])"
render_value(x::SymbolValue) = "(.sym $(x.tag))"
render_value(x::ReferenceValue) = "(.ref $(x.index))"
render_value(::UndefinedValue) = "Value.undef"
render_value(x::ArrayCountBound) = "(.int .i64 ((IntTy.i64.max - $(x.reserve)) / $(x.stride)))"
constval(ctx::Context, @nospecialize(x)) = render_value(literal(ctx, x))

render_operand(v::Variable) = ".var $(v.index)"
render_operand(v::Literal) = ".const $(render_value(v))"
render_operands(ops) = "[" * join(render_operand.(ops), ", ") * "]"
render_rhs(r::ArgRhs) = ".arg ($(render_operand(r.operand)))"
render_rhs(r::PrimRhs) = ".prim $(primitive_ir(r.operation)) $(render_operands(r.operands))"
render_rhs(r::CallRhs) = ".call $(r.callee) $(render_operands(r.operands))"

render_instruction(i::SetVariable) = ".set $(i.target) ($(render_rhs(i.rhs)))"
render_instruction(i::ReturnValue) = ".ret ($(render_operand(i.value)))"
render_instruction(::Fail) = ".fail"
render_exception(e) = e isa PrimOp ? "(PrimTag.exceptionName $(primitive_ir(e)))" : repr(e)
render_instruction(i::Raise) = i.value === nothing ? ".throw " * render_exception(i.exception) :
    ".rethrow ($(render_operand(i.value))) " * render_exception(i.exception)
render_instruction(i::Leave) = ".leave $(i.handlers)"
render_instruction(i::Enter{ProgramCounter}) = ".enter $(i.target.index)"
render_instruction(i::Cut) = ".cut [$(join(i.keep, ", "))]"
render_instruction(i::Jump{ProgramCounter}) = i.cond === nothing ?
    ".goto $(i.target.index)" : ".gotoIfNot ($(render_operand(i.cond))) $(i.target.index)"

function emit_program(io::IO, ctx::Context)
    binder, args = external_binder(ctx), external_args(ctx)
    for fn in ctx.fns
        println(io, "def $(fn.name).fn : Fn := ⟨$(fn.nvars), [")
        for (pc, st) in enumerate(fn.code)
            println(io, "  $(render_instruction(st.instruction))$(pc < length(fn.code) ? "," : "")")
        end
        println(io, "]⟩\n")
    end
    k = findfirst(g -> is_exception_cell(ctx, g), ctx.globals)
    cell = k === nothing ? "none" : "some $(k - 1)"
    println(io, "def prog$binder : Program := ⟨$(list(["$(fn.name).fn" for fn in ctx.fns])), $(list(external_names(ctx))), $cell⟩\n")
end

function array_element_type(ctx::Context, @nospecialize(T))
    scalar = scalar_model(T)
    if scalar !== nothing
        return scalar
    elseif T isa DataType && T <: Vector
        return modeltype(:vectorRef, array_element_type(ctx, eltype(T)))
    end
    pure_view(ctx, T)
    representation = hint_type(ctx, T; pure = true)
    return modeltype(:element, tag!(ctx, T), representation)
end

function hint_type(ctx::Context, @nospecialize(T); pure = false, heap_result = false)
    k = modelled(T)
    if k !== nothing
        S = CURRENT_MODELS[][k][2]
        S isa DataType && S <: Vector && return modeltype(:list, hint_type(ctx, eltype(S); pure = true))
        return hint_type(ctx, S; pure = true)
    end
    concrete_argument(T) || return modeltype(:raw)
    if dict_type(T)
        pure && return modeltype(:raw)
        tag = struct_tag!(ctx, T)
        return modeltype(:dictionary, tag, keytype(T), valtype(T))
    end
    scalar = scalar_model(T)
    scalar === nothing || return scalar
    if T <: Vector
        pure && return modeltype(:raw)
        E = eltype(T)
        E isa DataType && E <: Vector && return modeltype(:vecvec, array_element_type(ctx, eltype(E)))
        return modeltype(:vec, array_element_type(ctx, E))
    end
    tag = if T <: Type && length(T.parameters) == 1 && !(T.parameters[1] isa TypeVar)
        known_tag(ctx, T.parameters[1])
    elseif Base.issingletontype(T) && !(T <: Tuple)
        known_tag(ctx, T.instance)
    else
        0
    end
    tag === nothing && return modeltype(:raw)
    tag == 0 || return modeltype(:sym, tag)
    heap_fields = heap_result && T <: Tuple
    fields = Tuple(hint_type(ctx, F; pure = !heap_fields, heap_result = heap_fields) for F in fieldtypes(T))
    T <: Tuple && return modeltype(:tuple, fields)
    plain_struct(T) || return modeltype(:raw)
    tag = known_tag(ctx, struct_key(T))
    tag === nothing && return modeltype(:raw)
    ismutabletype(T) || return modeltype(:struct, tag, fields)
    return pure ? modeltype(:raw) : modeltype(:mstruct, tag, fields)
end

hint_ty(ctx, @nospecialize(T); kwargs...) = render_type(hint_type(ctx, T; kwargs...))
array_element_ty(ctx, @nospecialize(T)) = render_type(array_element_type(ctx, T))

function slot_type(fn::FnInfo, v::Int)
    nslots = length(fn.ci.slotnames)
    v < nslots && return CC.widenconst(fn.ci.slottypes[v+1])
    v - nslots + 1 <= length(fn.ci.ssavaluetypes) && return CC.widenconst(fn.ci.ssavaluetypes[v-nslots+1])
    return Any
end

function hint_names(fn::FnInfo, keep)
    nslots = length(fn.ci.slotnames)
    names = [k == 1 ? "self" : something(lean_ident(string(s)), "v$k") for (k, s) in enumerate(fn.ci.slotnames)]
    for loop in fn.loops
        k = loop.next + 1
        lean_ident(string(fn.ci.slotnames[k])) === nothing && (names[k] = "$(names[loop.item])_next")
    end
    roles = Dict{Int,String}()
    for loop in fn.loops
        roles[loop.state] = "$(names[loop.item])_state"
        loop.iter >= nslots && (roles[loop.iter] = "$(names[loop.item])_iter")
    end
    taken = Set{String}(names[s] for s in 1:fn.nargs if fn.assigned[s] == 1)
    result = Dict{Int,String}()
    for v in 0:fn.nvars-1
        keep[v+1] || continue
        if v < fn.nargs && fn.assigned[v+1] == 1
            result[v] = names[v+1]
            continue
        end
        base = v < nslots ? names[v+1] : get(roles, v, "t$(v - nslots + 1)")
        name = base
        k = 1
        while name in taken
            k += 1
            name = "$(base)_$k"
        end
        push!(taken, name)
        result[v] = name
    end
    return names, result
end

function stable_math(fn::FnInfo, v::Int, names)
    haskey(fn.stable_defs, v) || return nothing
    def = fn.stable_defs[v]
    ops = Any[]
    for o in def.operands
        if o isa Literal
            push!(ops, isfixed(typeof(o.value)) ? "($(o.value) : Int)" : nothing)
        elseif o isa FormalArgument
            fn.assigned[o.slot] == 1 && !(def.reads && o.slot in fn.modifies) || return nothing
            push!(ops, names[o.slot])
        else
            push!(ops, stable_math(fn, o.index, names))
        end
    end
    any(isnothing, ops) && return nothing
    def.tag === :vecLength && return "(($(ops[1])).length : Int)"
    once = v >= length(fn.ci.slotnames) || fn.assigned[v+1] == 1
    once && def.tag in (:toBig, :id) && ops[1] isa String && return ops[1]
    return (def.tag, ops)
end

function emit_hint(io::IO, ctx::Context, fn::FnInfo)
    nslots = length(fn.ci.slotnames)
    str(s) = "\"$s\""
    names, _ = hint_names(fn, falses(fn.nvars))
    params = ["($(str(names[s])), $(hint_ty(ctx, fn.sig.parameters[s])))" for s in 1:fn.nargs]
    nest, virtual = String[], Dict{Int,Vector{Int}}()
    for s in 1:fn.nargs
        v = nested_view(ctx, fn.sig.parameters[s])
        v === nothing && continue
        for l in nested_vectors(v)
            push!(get!(virtual, s, Int[]), length(params))
            push!(params, "($(str(names[s] * l.label)), $(hint_ty(ctx, l.type)))")
            push!(nest, "($(s - 1), $(list(string.(l.path .- 1))))")
        end
    end
    loops = String[]
    for (k, h) in enumerate(fn.heads)
        _, locals = hint_names(fn, h.keep)
        live = String[]
        for v in 0:fn.nvars-1
            h.keep[v+1] || continue
            if v < fn.nargs && fn.assigned[v+1] == 1
                push!(live, "($v, $(str(locals[v])), .param $v)")
            else
                T = slot_type(fn, v)
                if any(l -> l.next == v, fn.loops) && T isa Union && Nothing <: T
                    S = Base.typesplit(T, Nothing)
                    S isa DataType && S <: Tuple && (T = S)
                end
                ty = hint_type(ctx, T)
                fresh = v < nslots && v in fn.fresh && fn.assigned[v+1] == 1 && ty.tag in (:vec, :vecvec)
                push!(live, "($v, $(str(locals[v])), .$(fresh ? "fresh" : "val") $(render_type(ty)))")
            end
        end
        push!(loops, "{ name := \"loop$k\", pc := $(h.pc), line := $(h.line), phase := $(h.phase), " *
                     "handlers := $(list(string.(h.handlers))), live := $(list(live)) }")
    end
    T1 = fn.sig.parameters[1]
    math = collect(Base.issingletontype(T1) ? (1:fn.nargs-1) : (0:fn.nargs-1))
    olds = [s - 1 for s in sort(collect(fn.modifies)) if param_view(ctx, fn.sig.parameters[s]).kind !== :pure]
    mods = sort([k for s in fn.modifies for k in get(virtual, s, [s - 1])])
    println(io, "\ndef $(fn.name).hint : String := r#\"{ name := $(str(fn.name)), id := $(fn.id), nvars := $(fn.nvars),")
    println(io, "  params := $(list(params)),")
    println(io, "  ret := $(hint_ty(ctx, fn.rettype; heap_result = !hascontract(fn))), mods := $(list(string.(mods))),")
    println(io, "  loops := $(list(loops)),")
    println(io, "  lines := $(list([string(x.source.line) for x in fn.code if x.source !== nothing])),")
    gparams = ["($(str(global_name(g, k))), (.mstruct $GLOBAL_TAG [$(hint_ty(ctx, Core.get_binding_type(g.mod, g.name); pure = true))]))"
               for (k, g) in enumerate(ctx.globals)]
    println(io, "  math := $(list(string.(math))), olds := $(list(string.(olds))), globals := $(length(ctx.globals)),")
    println(io, "  gparams := $(list(gparams)), nest := $(list(nest)) }\"#")
end

function emit_library_hint(io::IO, ctx::Context, k::Int, spec::LibrarySpec)
    types = spec.self === nothing ? spec.types : Any[spec.self; spec.types]
    names = library_names(spec)
    str(s) = "\"$s\""
    params = ["($(str(n)), $(hint_ty(ctx, T)))" for (n, T) in zip(names, types)]
    mods = [i - 1 for (i, n) in enumerate(spec.names) if n in spec.modifies]
    olds = [i - 1 for (i, n) in enumerate(spec.names) if n in spec.modifies && view_of(ctx, types[i]).kind !== :pure]
    lib = library_proof_name(ctx, k)
    println(io, "\ndef $lib.hint : String := r#\"{ name := \"$lib\", id := $k, nvars := 0,")
    println(io, "  params := $(list(params)), ret := $(hint_ty(ctx, spec.result)), mods := $(list(string.(mods))),")
    println(io, "  math := $(list(string.(0:length(names)-1))), olds := $(list(string.(olds))) }\"#")
end

function emit(ctx::Context, name::String)
    io = IOBuffer()
    println(io, "set_option autoImplicit false")
    println(io, "set_option linter.unusedVariables false")
    println(io, "open Vjl\n")
    println(io, "namespace $name\n")
    emit_program(io, ctx)
    head = io
    io = IOBuffer()
    for (k, spec) in enumerate(ctx.library)
        emit_library_spec(io, ctx, k - 1, spec)
    end
    contracts = filter(hascontract, ctx.fns)
    for fn in contracts
        emit_spec(io, ctx, fn)
        println(io)
    end
    n = length(ctx.library)
    binder, args = external_binder(ctx), external_args(ctx)
    program = n == 0 ? "prog" : "(prog$args)"
    assumed = join(("LibSpec ext$(k - 1) $(library_proof_name(ctx, k - 1)).spec → " *
                    (spec.impure ? "" : "Deterministic ext$(k - 1) → ") for (k, spec) in enumerate(ctx.library)))
    given = n == 0 ? "" : "∀$binder, $assumed"
    for fn in contracts
        println(io, "abbrev $(fn.name).id : Nat := $(fn.id)")
        T = first(fn.sig.parameters)
        if T <: Function && Base.issingletontype(T)
            println(io, "abbrev $(fn.name).self : Value := $(constval(ctx, T.instance))")
        end
        println(io, "def $(fn.name).Claim : Prop := $(given)Vjl.Correct $program $(fn.name).id $(fn.name).spec\n")
    end
    defined = [fn for fn in contracts if fn.id in ctx.defined]
    satisfiable = [fn for fn in contracts if !isempty(fn.requires)]
    for fn in satisfiable
        println(io, "def $(fn.name).Satisfiable : Prop := ∃ args heap, $(fn.name).spec.pre args heap\n")
    end
    println(io, "def Claims : Prop := ", join([["$(fn.name).Claim" for fn in contracts];
                                               ["$(fn.name).Defined" for fn in defined];
                                               ["$(fn.name).Satisfiable" for fn in satisfiable];
                                               ["$(library_proof_name(ctx, k)).Realizable" for k in 0:n-1 if claims_realizable(ctx.library[k+1])]], " ∧ "), "\n")
    for fn in ctx.fns
        (fn.user || hascontract(fn)) && emit_hint(io, ctx, fn)
    end
    for (k, spec) in enumerate(ctx.library)
        emit_library_hint(io, ctx, k - 1, spec)
    end
    n == 0 || println(io, "\ndef libraries : List String := $(list(["\"$(library_proof_name(ctx, k))\"" for k in 0:n-1]))")
    for fn in satisfiable
        w = try
            Base.invokelatest(witness_proof, ctx, fn)
        catch e
            e isa Unsupported || rethrow()
            nothing
        end
        w === nothing || println(io, "\ndef $(fn.name).witness : String := r#\"$w\"#")
    end
    for (k, r) in enumerate(ctx.realize)
        println(io, "\ndef $(library_proof_name(ctx, k - 1)).realize : String := r#\"$r\"#")
    end
    for (loop, text) in translate_cuts!(ctx)
        println(io, "\ndef $loop.default : String := r#\"$text\"#")
    end
    for d in values(ctx.specdefs)
        d.name in ctx.binders &&
            unsupported("the name `$(d.name)` stands for both a variable and a @spec function in the contracts")
    end
    println(io, "\nend $name")
    foreach(t -> print(head, t), ctx.specdef_text)
    print(head, String(take!(io)))
    imports = "import Vjl\n"
    if !isempty(ctx.spec_imports)
        imports *= join(("import $m\n" for m in sort!(collect(ctx.spec_imports)))) * "noncomputable section\nopen scoped Classical\n"
    end
    return imports * String(take!(head))
end
