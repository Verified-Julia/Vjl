# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function spread(lw::Lowering, arg)
    T = arg.T
    T isa DataType && T <: Tuple && isconcretetype(T) ||
        unsupported("splatting a value of type $T")
    return field_args(lw, arg, 1:fieldcount(T))
end

function field_args(lw::Lowering, arg, indices)
    T = arg.T
    L = arg.raw === nothing ? nothing : lattice(lw, arg.raw)
    known = L isa Core.PartialStruct && length(L.fields) == fieldcount(T) ? L.fields : nothing
    return map(indices) do k
        F = if arg.c !== nothing
            Core.Const(getfield(something(arg.c), k))
        elseif known !== nothing
            known[k]
        else
            fieldtype(T, k)
        end
        if representable_constant(F)
            return (op = () -> literal(lw.ctx, F.val), T = CC.widenconst(F), c = Some{Any}(F.val), raw = nothing)
        end
        t = newtemp(lw)
        push!(lw.pre, SetVariable(t, PrimRhs(primop(:field, k), arg.op())))
        (op = () -> Variable(t), T = CC.widenconst(F), c = nothing, raw = nothing)
    end
end

function library_match(lw::Lowering, fn_arg, args)
    kw = fn_arg.c !== nothing && something(fn_arg.c) === Core.kwcall && length(args) >= 2
    callee = kw ? args[2] : fn_arg
    pos = kw ? args[3:end] : args
    ats = Any[a.T for a in pos]
    selected = nothing
    for spec in library_candidates(lw.ctx)
        if spec.self === nothing
            callee.c !== nothing && something(callee.c) === spec.callee || continue
        else
            callee.T === spec.self || continue
        end
        n = length(ats)
        n + length(spec.keywords) == length(spec.types) && ats == spec.types[1:n] || continue
        kw == !isempty(spec.keywords) || continue
        idxs = nothing
        if kw
            T = args[1].T
            T isa DataType && T <: NamedTuple && isconcretetype(T) && fieldcount(T) == length(spec.keywords) || continue
            all(key -> hasfield(T, key), spec.keywords) || continue
            idxs = [Base.fieldindex(T, key) for key in spec.keywords]
            all(fieldtype(T, i) <: ty for (i, ty) in zip(idxs, spec.types[n+1:end])) || continue
        end
        if selected !== nothing
            target = spec.self === nothing ? spec.callee : spec.self
            unsupported("multiple @library contracts match the call to $target")
        end
        selected = (spec, spec.self === nothing ? pos : [callee; pos], idxs)
    end
    if selected === nothing
        spec = kw ? nothing : dependency_contract(lw.ctx, callee, ats)
        spec === nothing && return nothing
        selected = (spec, pos, nothing)
    end
    spec, actual, idxs = selected
    idxs === nothing || (actual = [actual; field_args(lw, args[1], idxs)])
    return library_slot!(lw.ctx, spec), actual
end

function test_value(lw::Lowering, test, op)
    r = newtemp(lw)
    if test isa ModelType
        push!(lw.pre, SetVariable(r, PrimRhs(primop(:isa, test), op)))
        return r
    end
    done = newlabel(lw)
    push!(lw.pre, SetVariable(r, PrimRhs(primop(:isa, modeltype(:tuple, test.n)), op)), Jump(Variable(r), done))
    for (k, field) in enumerate(test.fields)
        f = newtemp(lw)
        push!(lw.pre, SetVariable(f, PrimRhs(primop(:field, k), op)))
        q = test_value(lw, field, Variable(f))
        push!(lw.pre, SetVariable(r, ArgRhs(Variable(q))), Jump(Variable(r), done))
    end
    push!(lw.pre, done)
    return r
end

function method_matches(@nospecialize(sig))
    matches = Base._methods_by_ftype(sig, -1, Base.get_world_counter())
    return matches isa Vector ? matches : nothing
end

function signature_hints(ctx, matches, k)
    hints = Any[]
    matches === nothing && return hints
    for m in matches
        within(ctx.mod, m.method.module) || continue
        params = Base.unwrap_unionall(m.spec_types).parameters
        k + 1 <= length(params) || continue
        P = params[k + 1]
        P isa Core.TypeofVararg && continue
        for U in Base.uniontypes(P)
            U isa DataType && isconcretetype(U) && push!(hints, U)
        end
    end
    return hints
end

function dispatch_options(lw::Lowering, fn_arg, args, k)
    head = fn_arg.c === nothing ? fn_arg.T : Core.Typeof(something(fn_arg.c))
    static = Any[a.T for a in args]
    matches = method_matches(Tuple{head, static...})
    found = candidates(lw.ctx, args[k].T, signature_hints(lw.ctx, matches, k))
    matches === nothing && return found
    return filter(found) do (U, _)
        static[k] = U
        applicable = method_matches(Tuple{head, static...})
        static[k] = args[k].T
        applicable === nothing || !isempty(applicable)
    end
end

function dispatch(lw::Lowering, fn_arg, args, positions, i)
    push!(lw.growth.dynamic, i)
    options = [dispatch_options(lw, fn_arg, args, k) for k in positions]
    (all(!isempty, options) && prod(length, options) <= 400) ||
        unsupported("a call with arguments ($(join((a.T for a in args), ", "))), dispatched at run time")
    result = newtemp(lw)
    done = newlabel(lw)
    for combination in Iterators.product(options...)
        next = newlabel(lw)
        specialised = copy(args)
        for (k, (T, test)) in zip(positions, combination)
            t = test_value(lw, test, args[k].op())
            push!(lw.pre, Jump(Variable(t), next))
            specialised[k] = (op = args[k].op, T = T, c = nothing, raw = nothing)
        end
        mark = length(lw.pre)
        value = try
            call(lw, fn_arg, specialised, i)
        catch e
            e isa Unsupported || rethrow()
            resize!(lw.pre, mark)
            nothing
        end
        if value === nothing
            push!(lw.pre, Fail())
        else
            push!(lw.pre, SetVariable(result, value), Jump(nothing, done))
        end
        push!(lw.pre, next)
    end
    push!(lw.pre, Fail(), done)
    delete!(lw.fn.stable_defs, ssavar(lw, i))
    return ArgRhs(Variable(result))
end

function collect_vector(c, itr, isz, ::Type{R}, ::Type{RT}) where {R,RT}
    shape = Base._similar_shape(itr, isz)
    item = iterate(itr)
    item === nothing && return Base._similar_for(c, R, itr, isz, shape)
    first_value, state = item
    dest = Base._similar_for(c, typeof(first_value), itr, isz, shape)
    return Base.collect_to_with_first!(dest, first_value, itr, state)::RT
end

function vector_collection_type(ats)
    length(ats) == 4 || return nothing
    A, G, E, S = ats
    A <: Vector && G <: Base.Generator && G.parameters[1] === A && G.parameters[2] <: Function &&
        E === Base.EltypeUnknown && S === Base.HasShape{1} || return nothing
    m = which(Base._collect, Tuple{ats...})
    m.module === Base && m === which(Base._collect, Tuple{Vector{Int64}, Base.Generator{Vector{Int64},typeof(abs)}, E, S}) ||
        return nothing
    default_method(getproperty, Any[G, Symbol]) || return nothing
    R = Base._return_type(Base._iterator_upper_bound, Tuple{G})
    isfixed(R) || R in (Bool, Float64, BigInt) || return nothing
    shape = Base._return_type(Base._similar_shape, Tuple{G, S})
    Base._return_type(Base._similar_for, Tuple{A, Type{R}, G, S, shape}) === Vector{R} || return nothing
    Base._return_type(iterate, Tuple{G}) <: Union{Nothing, Tuple{R,Any}} || return nothing
    return R
end

function lower_library_call(lw, fn_arg, ats, i, found)
    k, actual = found
    signature = Tuple{fn_arg.T, ats...}
    source = fn_arg.c === nothing ? fn_arg.T : something(fn_arg.c)
    spec = lw.ctx.library[k + 1]
    inferred = CC.widenconst(lw.ci.ssavaluetypes[i])
    spec.result <: inferred ||
        unsupported("the @library contract of $source declares the result type $(spec.result), but Julia infers $inferred for the call")
    record_library_storage!(lw, spec, actual)
    record_array_library!(lw, spec, actual)
    bindings = operand_shape(actual, spec.names)
    select_evidence!(lw, :library, source, signature, lw.ci.ssavaluetypes[i], bindings, primop(:ext, k))
    op = primop(:ext, k)
    lw.ctx.exceptions && (op = recording_exception(lw, op))
    return PrimRhs(op, Operand[a.op() for a in actual])
end

function lower_builtin(lw, f::Core.Builtin, args, ats, i)
    consts = Any[a.c for a in args]
    if f === (===) && length(ats) == 2 && all(matrix_type, ats)
        select_evidence!(lw, :builtin, f, Tuple{typeof(f), ats...}, lw.ci.ssavaluetypes[i], operand_shape(args), MatrixOperation(:egal))
        return lower_matrix(lw, :egal, args)
    end
    first = length(lw.pre) + 1
    kind, result = if f === Core.setglobal! && length(args) == 3 && args[1].c !== nothing && args[2].c !== nothing
        g = GlobalRef(something(args[1].c), something(args[2].c))
        isconst(g.mod, g.name) && unsupported("assignment to the constant $(g.mod).$(g.name)")
        args[3].T <: Core.get_binding_type(g.mod, g.name) ||
            unsupported("assignment to $(g.name) that needs a conversion")
        WriteGlobal, PrimRhs(primop(:setMut, 1), Literal(ReferenceValue(global_ref!(lw.ctx, g))), args[3].op())
    elseif f === Core.getglobal && length(args) == 2 && args[1].c !== nothing && args[2].c !== nothing &&
           !isconst(something(args[1].c), something(args[2].c))
        g = GlobalRef(something(args[1].c), something(args[2].c))
        ReadGlobal, PrimRhs(primop(:getMut, 1), Literal(ReferenceValue(global_ref!(lw.ctx, g))))
    elseif f === Core.get_binding_type
        return nothing
    elseif f === Core.ifelse && length(args) == 3 && args[1].T === Bool
        SelectValue, select_value!(lw, args[1].op(), args[2].op(), args[3].op())
    elseif f === Core.Intrinsics.xor_int && length(args) == 2 && args[1].T === Bool && args[2].T === Bool
        t = newtemp(lw)
        push!(lw.pre, SetVariable(t, PrimRhs(:boolEq, args[1].op(), args[2].op())))
        BooleanXor, PrimRhs(:not, Variable(t))
    elseif f === Core.Intrinsics.zext_int && length(args) == 2 && args[1].c !== nothing &&
           isfixed(something(args[1].c)) && args[2].T === Bool
        T = something(args[1].c)
        ExtendBoolean, select_value!(lw, args[2].op(), Literal(one(T)), Literal(zero(T)))
    elseif f === Core._apply_iterate
        length(args) >= 2 || unsupported("a malformed splatted call")
        SplatCall, call(lw, args[2], reduce(vcat, map(a -> spread(lw, a), args[3:end]); init = Any[]), i)
    else
        p = builtin(lw.ctx, f, ats, consts, lw.ci.ssavaluetypes[i])
        p === :static && return nothing
        p === nothing && unsupported("the builtin call $(f)($(join(ats, ", ")))")
        if p isa Primitive
            select_evidence!(lw, :builtin, f, Tuple{typeof(f), ats...}, lw.ci.ssavaluetypes[i], operand_shape(args), p.op)
            return apply(lw, p, args)
        end
        t = test_value(lw, p[2], args[1].op())
        if p[1] === :isa
            TestTuple, ArgRhs(Variable(t))
        else
            guard!(lw, Variable(t), lw.catchable ? "TypeError" : nothing)
            AssertTuple, ArgRhs(args[1].op())
        end
    end
    start, stop = newlabel(lw), newlabel(lw)
    insert!(lw.pre, first, start)
    push!(lw.pre, stop)
    expansion = BuiltinExpansion(kind, lw.fn.id, lw.current, start, stop, nothing)
    push!(lw.expansions, PendingBuiltin(f, Tuple{typeof(f), ats...}, lw.ci.ssavaluetypes[i], operand_shape(args), expansion))
    return result
end

function lower_known_method(lw, fn_arg, args, ats, i)
    f = something(fn_arg.c)
    consts = Any[a.c for a in args]
    result = lw.ci.ssavaluetypes[i]
    if f === Base._collect
        R = vector_collection_type(ats)
        if R !== nothing
            select_evidence!(lw, :method, f, Tuple{typeof(f), ats...}, result, operand_shape(args), :typedVectorCollection)
            static(v) = (op = () -> literal(lw.ctx, v), T = singleton_type(v), c = Some(v), raw = QuoteNode(v))
            return call(lw, static(collect_vector), Any[args[1], args[2], args[4], static(R), static(AbstractVector{<:R})], i)
        end
    end
    if f === getproperty && length(args) == 2 && consts[1] !== nothing && consts[2] !== nothing &&
       something(consts[1]) isa Module && something(consts[2]) isa Symbol &&
       isconst(something(consts[1]), something(consts[2])) && default_method(f, ats)
        return nothing
    end
    if representable_constant(result) && !(f isa Type && f <: Vector) &&
       !any(c -> c !== nothing && something(c) isa Module && within(lw.ctx.mod, something(c)), consts) &&
       all(T -> isconcretetype(T) || T isa DataType && T <: Type, ats) &&
       CC.is_removable_if_unused(Base.infer_effects(f, Tuple{ats...}))
        return ArgRhs(literal(lw.ctx, result.val))
    end
    big_product = f === (*) && 3 <= length(ats) <= 5 && all(==(BigInt), ats)
    scalar_vcat = f === vcat && length(ats) == 2 && isinteger_type(ats[2]) && ats[1] === Vector{ats[2]}
    matrix = matrix_operation(f, ats)
    if matrix !== nothing
        m = which(f, Tuple{ats...})
        standard_method(f, ats, m) || unsupported("the redefined matrix method $m")
        select_evidence!(lw, :method, f, Tuple{singleton_type(f), ats...}, result, operand_shape(args), matrix)
        return lower_matrix(lw, matrix.kind, args)
    end
    dict = dict_operation(f, ats)
    if dict !== nothing
        m = which(f, Tuple{ats...})
        standard_method(f, ats, m) || unsupported("the redefined dictionary method $m")
        dict_dispatch(dict.dictionary, dict.kind)
        select_evidence!(lw, :method, f, Tuple{singleton_type(f), ats...}, result, operand_shape(args), primop(dict))
        return lower_dict(lw, dict, args)
    end
    p = primitive(lw.ctx, f, ats, consts)
    if p !== nothing || big_product || scalar_vcat
        m = which(f, Tuple{ats...})
        standard_method(f, ats, m) || unsupported("$(f)($(join(ats, ", "))) is redefined in $(parentmodule(m))")
        operation = if big_product
            primop(:bigMul)
        elseif scalar_vcat
            (vector_allocation(lw.ctx, :vecOf, ats[2]), primop(:vecConcat))
        else
            p.op
        end
        signature = Tuple{singleton_type(f), ats...}
        if operation isa PrimOp && info(operation).growth !== :none
            element = eltype(ats[1])
            if i in lw.growth.dynamic
                op = vector_growth_op(operation.tag, element, :unknown)
                select_evidence!(lw, :method, f, signature, result, operand_shape(args), op)
                return apply(lw, Primitive(op, p.sel, p.pure; allocation = p.allocation), args)
            end
            lw.growth.calls[i] = (; f, signature, result, operands = operand_shape(args), element)
        else
            select_evidence!(lw, :method, f, signature, result, operand_shape(args), operation)
        end
        if big_product
            ops = [a.op() for a in args]
            acc = first(ops)
            for op in ops[2:end-1]
                t = newtemp(lw)
                push!(lw.pre, SetVariable(t, PrimRhs(:bigMul, acc, op)))
                acc = Variable(t)
            end
            return PrimRhs(:bigMul, acc, last(ops))
        elseif scalar_vcat
            v, x = (a.op() for a in args)
            tail = bind!(lw, PrimRhs(operation[1], x))
            guard_vector_allocation!(lw, :vecConcat, ats[2], [v, tail])
            return PrimRhs(operation[2], v, tail)
        end
        if p.op !== nothing
            def = stable_def(lw.ctx, lw.fn, p, Any[a.raw for a in args], consts, a -> ssavar(lw, a.id))
            def === nothing || (lw.fn.stable_defs[ssavar(lw, i)] = def)
        end
        return apply(lw, p, args)
    end
    return lower_julia_call(lw, fn_arg, args, Tuple{singleton_type(f), ats...}, i)
end

function lower_julia_call(lw, fn_arg, args, sig, i)
    method = try
        which(sig)
    catch
        unsupported("no unique method for $(sig_string(sig))")
    end
    callee = try
        callee_id!(lw.ctx, sig; inbounds = lw.unchecked[i])
    catch e
        e isa Unsupported && lw.fn.user || rethrow()
        m = which(lw.fn.sig)
        line = source_lines(lw.fn, lw.nstmts)[i]
        line == 0 && (line = m.line)
        unsupported("in $(m.name) at $(m.file):$line, calling $(sig_string(sig)): $(e.msg)")
    end
    push!(lw.fn.callees, callee)
    raw = Any[fn_arg.raw; Any[a.raw for a in args]]
    if method.isva
        resize!(raw, method.nargs)
        raw[end] = nothing
    end
    push!(lw.fn.storage.calls, (callee, raw))
    ops = [fn_arg.op(); [a.op() for a in args]]
    if method.isva
        fixed = Int(method.nargs) - 1
        t = newtemp(lw)
        push!(lw.pre, SetVariable(t, PrimRhs(primop(:tuple), ops[fixed+1:end])))
        ops = [ops[1:fixed]; Variable(t)]
    end
    return CallRhs(callee, ops)
end

function call(lw::Lowering, @nospecialize(fn_arg), args, i)
    ats = Any[a.T for a in args]
    found = library_match(lw, fn_arg, args)
    found === nothing || return lower_library_call(lw, fn_arg, ats, i, found)
    if fn_arg.c !== nothing
        f = something(fn_arg.c)
        if !isempty(ats) && ats[1] <: Dict && f in (getfield, setfield!, getproperty, setproperty!, isdefined)
            unsupported("reading or writing a Dict's internal hash table")
        end
        f isa Core.Builtin && return lower_builtin(lw, f, args, ats, i)
    elseif !isconcretetype(fn_arg.T)
        unsupported("a call whose target is not known statically")
    end
    dynamic = findall(T -> !(T <: Type ? type_argument(T) : isconcretetype(T)), ats)
    isempty(dynamic) || return dispatch(lw, fn_arg, args, dynamic, i)
    fn_arg.c === nothing && return lower_julia_call(lw, fn_arg, args, Tuple{fn_arg.T, ats...}, i)
    return lower_known_method(lw, fn_arg, args, ats, i)
end
