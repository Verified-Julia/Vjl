# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

module Exact
add(a::Integer, b::Integer) = big(a) + big(b)
sub(a::Integer, b::Integer) = big(a) - big(b)
mul(a::Integer, b::Integer) = big(a) * big(b)
neg(a::Integer) = -big(a)
pow(a::Integer, b::Integer) = b < 0 ? throw(DomainError(b)) : big(a)^b
absolute(a::Integer) = abs(big(a))
total(xs) = sum(big, xs; init = big(0))
quotient(a::Integer, b::Integer) = div(big(a), big(b))
floored(a::Integer, b::Integer) = fld(big(a), big(b))
end

const EXACT = Dict((:+, 2) => Exact.add, (:-, 2) => Exact.sub, (:*, 2) => Exact.mul, (:-, 1) => Exact.neg,
                   (:^, 2) => Exact.pow, (:abs, 1) => Exact.absolute, (:sum, 1) => Exact.total,
                   (:÷, 2) => Exact.quotient, (:div, 2) => Exact.quotient, (:fld, 2) => Exact.floored)

binary_chain(ex) = ex isa Expr && ex.head === :call && ex.args[1] in (:+, :*) && length(ex.args) > 3 ?
    binary_chain(Expr(:call, ex.args[1], Expr(:call, ex.args[1:end-1]...), ex.args[end])) : ex

function exact_expr(ex)
    ex = binary_chain(ex)
    ex isa Expr || return ex
    key = ex.head === :call ? (ex.args[1], length(ex.args) - 1) : nothing
    key !== nothing && haskey(EXACT, key) &&
        return Expr(:call, EXACT[key], map(exact_expr, ex.args[2:end])...)
    return Expr(ex.head, map(exact_expr, ex.args)...)
end

function attempt(f)
    try
        return Some(f())
    catch
        return nothing
    end
end

function witness_candidates(@nospecialize(T), depth = 0)
    depth > 2 && return Any[]
    type_argument(T) && return Any[only(T.parameters)]
    k = modelled(T)
    if k !== nothing
        S = CURRENT_MODELS[][k][2]
        out = Any[]
        for c in witness_candidates(S, depth)
            v = attempt(() -> T(c))
            v === nothing || attempt(() -> as_model(deepcopy(something(v)))) === nothing || push!(out, something(v))
        end
        return out
    end
    T === Bool && return Any[false, true]
    isfixed(T) && return Any[T(x) for x in (0, 1, 2, 3, -1, 5, 10, 100) if typemin(T) <= x <= typemax(T)]
    T === BigInt && return Any[big(x) for x in (0, 1, 2, 3, -1, 5, 10, 100)]
    T === Nothing && return Any[nothing]
    T === String && return Any["", "a", "ab"]
    T === Float64 && return Any[0.0, 1.0]
    if matrix_type(T)
        cs = witness_candidates(eltype(T), depth + 1)
        return Any[fill(c, r, s) for c in cs[1:min(end, 3)] for (r, s) in ((0, 0), (1, 1), (2, 2), (2, 3))]
    end
    if dict_type(T)
        ks = witness_candidates(keytype(T), depth + 1)
        vs = witness_candidates(valtype(T), depth + 1)
        out = Any[T()]
        for k in ks[1:min(end, 3)], v in vs[1:min(end, 3)]
            push!(out, T(k => v))
        end
        length(ks) >= 2 && length(vs) >= 2 && push!(out, T(ks[1] => vs[1], ks[2] => vs[2]))
        return out
    end
    if T isa DataType && T <: Vector
        cs = witness_candidates(eltype(T), depth + 1)
        out = Any[T()]
        for c in cs[1:min(end, 4)]
            push!(out, T([c]))
        end
        for c in cs[1:min(end, 3)], d in cs[1:min(end, 3)]
            push!(out, T([c, d]))
        end
        length(cs) >= 3 && push!(out, T(cs[1:3]))
        return out
    end
    if T isa DataType && isstructtype(T) && isconcretetype(T) && (T <: Tuple || plain_struct(T))
        fields = [witness_candidates(F, depth + 1)[1:min(end, 3)] for F in fieldtypes(T)]
        any(isempty, fields) && return Any[]
        make = T <: Tuple ? (xs -> Tuple(xs)) : (xs -> T(xs...))
        made = (attempt(() -> make(collect(c))) for c in Iterators.product(fields...))
        return Any[something(v) for v in made if v !== nothing]
    end
    return Any[]
end

function find_witness(ctx::Context, fn::FnInfo)
    T1 = fn.sig.parameters[1]
    slots = collect(Base.issingletontype(T1) ? (2:fn.nargs) : (1:fn.nargs))
    pools = [witness_candidates(fn.sig.parameters[s]) for s in slots]
    any(isempty, pools) && return nothing
    whole = foldr((r, acc) -> acc === nothing ? r : Expr(:&&, r, acc), fn.requires; init = nothing)
    needed = free_symbols(whole)
    names = fn.ci.slotnames[slots]
    used = findall(in(needed), names)
    statics = Expr(:block, (:($k = $(QuoteNode(v))) for (k, v) in static_parameters(fn))...)
    predicate = try
        Core.eval(which(fn.sig).module, Expr(:let, statics, Expr(:->, Expr(:tuple, names[used]...), exact_expr(whole))))
    catch
        return nothing
    end
    for combo in Iterators.take(Iterators.product(pools...), 20000)
        values = attempt(() -> Any[deepcopy(v) for v in combo])
        values === nothing && continue
        values = something(values)
        holds = attempt(() -> Base.invokelatest(predicate, values[used]...))
        holds !== nothing && something(holds) === true && return values
    end
    return nothing
end

dict_rows(d::Dict) = sort!(collect(d); by = first)

function as_model(x)
    k = modelled(typeof(x))
    k === nothing && return x
    return CURRENT_MODELS[][k][2](x)
end

function content_literal(x)
    x = as_model(x)
    x isa Type && return "()"
    x isa Bool && return string(x)
    x isa Integer && return "($x : Int)"
    x === nothing && return "()"
    x isa String && return lean_bytes(x)
    x isa Float64 && return float_literal(x)
    dict_type(typeof(x)) && return "([$(join(("(($k : Int), ($v : Int))" for (k, v) in dict_rows(x)), ", "))] : $(rep(typeof(x))))"
    matrix_type(typeof(x)) && return "(MatrixValue.mk $(size(x, 1)) $(size(x, 2)) $(content_literal(vec(x))))"
    x isa Vector && return "([$(join(map(content_literal, x), ", "))] : $(rep(typeof(x))))"
    T = typeof(x)
    fs = Any[getfield(x, i) for i in 1:fieldcount(T)]
    isempty(fs) && return "()"
    return foldr((f, acc) -> acc === nothing ? content_literal(f) : "($(content_literal(f)), $acc)", fs; init = nothing)
end

function runtime_value(ctx, x, heap::Vector{String}, words = IdDict(), refs = IdDict())
    haskey(words, x) && return words[x]
    return words[x] = runtime_word(ctx, as_model(x), heap, words, refs)
end

function runtime_word(ctx, x, heap, words, refs)
    x isa Type && return constval(ctx, x)
    x === nothing && return ".nothing"
    x isa Bool && return "(.bool $x)"
    x isa BigInt && return "(.big ($x))"
    x isa String && return "(.str $(lean_bytes(x)))"
    x isa Float64 && return "(.float $(float_literal(x)))"
    isfixed(typeof(x)) && return "(.int .$(INT_TYPES[typeof(x)]) ($x))"
    x isa Tuple && return "(.tuple [$(join((runtime_value(ctx, y, heap, words, refs) for y in x), ", "))])"
    if dict_type(typeof(x))
        k, v = INT_TYPES[keytype(x)], INT_TYPES[valtype(x)]
        rows = join(("(.tuple [.int .$k ($a), .int .$v ($b)])" for (a, b) in dict_rows(x)), ", ")
        push!(heap, "(.mut $(struct_tag!(ctx, typeof(x))) [(.tuple [$rows])])")
        refs[x] = length(heap) - 1
        return "(.ref $(refs[x]))"
    end
    if matrix_type(typeof(x))
        backing = length(heap)
        elems = join((runtime_value(ctx, y, heap, words, refs) for y in x), ", ")
        push!(heap, "(.vec [$elems] $(array_element_ty(ctx, eltype(x))))", "(.mut $MATRIX_HEADER_TAG [])")
        return "(matrixDescriptor $(backing + 1) $backing 0 $(size(x, 1)) $(size(x, 2)))"
    end
    if x isa Vector
        elems = join((runtime_value(ctx, y, heap, words, refs) for y in x), ", ")
        push!(heap, "(.vec [$elems] $(array_element_ty(ctx, eltype(x))))")
        refs[x] = length(heap) - 1
        return "(.ref $(refs[x]))"
    end
    T = typeof(x)
    fields = join((runtime_value(ctx, getfield(x, i), heap, words, refs) for i in 1:fieldcount(T)), ", ")
    if ismutabletype(T)
        push!(heap, "(.mut $(struct_tag!(ctx, T)) [$fields])")
        refs[x] = length(heap) - 1
        return "(.ref $(refs[x]))"
    end
    return "(.struct $(struct_tag!(ctx, T)) [$fields])"
end

function vector_content(ctx, elements, E, words)
    p = pure_view(ctx, E)
    contents = [p.head === :raw ? words[x] : content_literal(x) for x in elements]
    return "([$(join(contents, ", "))] : List $(lean_type_arg(lean_type(p))))"
end

function witness_proof(ctx::Context, fn::FnInfo)
    values = find_witness(ctx, fn)
    values === nothing && return nothing
    heap = String[]
    for g in ctx.globals
        v = getglobal(g.mod, g.name)
        push!(heap, "(.mut $GLOBAL_TAG [$(runtime_value(ctx, v, String[]))])")
    end
    T1 = fn.sig.parameters[1]
    args = String[]
    Base.issingletontype(T1) && push!(args, constval(ctx, T1 <: Function ? T1.instance : T1.parameters[1]))
    binders = String[]
    words, refs = IdDict(), IdDict()
    for (k, v) in enumerate(values)
        before = length(heap)
        push!(args, runtime_value(ctx, v, heap, words, refs))
        view = param_view(ctx, singleton_type(v))
        if view.kind === :nested
            leaves = nested_vectors(view)
            inner(x, l) = foldl((y, k) -> getfield(y, k), l.path; init = x)
            append!(binders, (string(refs[inner(v, l)]) for l in leaves))
            for l in leaves
                l.view.kind === :vecvec && push!(binders, "[$(join((refs[row] for row in inner(v, l)), ", "))]")
            end
            push!(binders, content_literal(v))
        elseif view.kind === :pure
            push!(binders, content_literal(v))
        elseif view.kind === :matrix
            push!(binders, string(before), string(before + 1), "0", content_literal(v))
        elseif view.kind === :vec
            push!(binders, string(refs[v]), vector_content(ctx, v, eltype(v), words))
        elseif view.kind === :vecvec
            row_refs = join((refs[row] for row in v), ", ")
            rows = join((vector_content(ctx, row, eltype(eltype(v)), words) for row in v), ", ")
            push!(binders, string(refs[v]), "[$row_refs]", "([$rows] : $(view.type))")
        else
            push!(binders, string(length(heap) - 1), content_literal(v))
        end
    end
    for g in ctx.globals
        v = getglobal(g.mod, g.name)
        push!(binders, is_exception_cell(ctx, g) ? runtime_value(ctx, v, String[]) : content_literal(v))
    end
    return "⟨[$(join(args, ", "))], [$(join(heap, ", "))], by dsimp only [$(fn.name).spec]; " *
           "exact ⟨$(join([binders; "by vjl_witness"], ", "))⟩⟩"
end
