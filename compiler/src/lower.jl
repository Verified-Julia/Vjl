# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

newtemp(lw::Lowering) = lw.nslots + lw.nstmts + (lw.ntemps += 1) - 1
newlabel(lw::Lowering) = Label(lw.labels += 1)

function bind!(lw::Lowering, r::Rhs)
    t = newtemp(lw)
    push!(lw.pre, SetVariable(t, r))
    return Variable(t)
end

argument(lw::Lowering, @nospecialize(a)) =
    (op = () -> operand(lw, a), T = widened(lw, a),
     c = (K = lattice(lw, a); K isa Core.Const ? Some{Any}(K.val) : nothing), raw = a)

exception_slot(lw::Lowering) = global_ref!(lw.ctx, GlobalRef(lw.ctx.mod, EXCEPTION))
cell(lw::Lowering) = Literal(ReferenceValue(exception_slot(lw)))
store_exception(lw::Lowering, value::Operand) = PrimRhs(primop(:setMut, 1), cell(lw), value)
recording_exception(lw::Lowering, op::PrimOp) = primop(:checked, true, Some(exception_slot(lw)), op)

select(p::Primitive, args) = Operand[s isa Int ? args[s].op() : s for s in p.sel]

function operand(lw::Lowering, @nospecialize(x))
    T = lattice(lw, x)
    representable_constant(T) && return literal(lw.ctx, T.val)
    if x isa GlobalRef

        t = newtemp(lw)
        push!(lw.pre, SetVariable(t, PrimRhs(primop(:getMut, 1), Literal(ReferenceValue(global_ref!(lw.ctx, x))))))
        return Variable(t)
    elseif x isa Core.SlotNumber
        push!(lw.uses[lw.current], slotvar(x.id))
        return Variable(slotvar(x.id))
    elseif x isa Core.SSAValue
        lw.skipped[x.id] && unsupported("a value of type $(CC.widenconst(T)) computed at compile time")
        push!(lw.uses[lw.current], ssavar(lw, x.id))
        return Variable(ssavar(lw, x.id))
    end
    unsupported("the constant $(repr(T isa Core.Const ? T.val : x))")
end

function guard!(lw::Lowering, condition, exception = nothing; value = nothing)
    failed, done = newlabel(lw), newlabel(lw)
    push!(lw.pre, Jump(condition, failed), Jump(nothing, done), failed)
    if exception === nothing
        push!(lw.pre, Fail())
    else
        if lw.ctx.exceptions
            thrown = value === nothing ? opaque_exception(exception) : value()
            bind!(lw, store_exception(lw, thrown))
        end
        push!(lw.pre, Raise(exception))
    end
    push!(lw.pre, done)
end

function select_value!(lw::Lowering, condition, yes, no)
    t = newtemp(lw)
    otherwise, done = newlabel(lw), newlabel(lw)
    push!(lw.pre, Jump(condition, otherwise), SetVariable(t, ArgRhs(yes)), Jump(nothing, done),
          otherwise, SetVariable(t, ArgRhs(no)), done)
    return ArgRhs(Variable(t))
end

function apply(lw::Lowering, p::Primitive, args)
    ops = select(p, args)
    p.op === nothing && return ArgRhs(only(ops))
    record_array_write!(lw, p.op.tag, args, p.sel)
    record_growth_access!(lw, p.op.tag, args)
    if p.guard !== nothing && lw.catchable
        ok = bind!(lw, PrimRhs(p.guard, ops))
        guard!(lw, ok, p.op; value = () -> raised_value!(lw, p.op, ops))
    end
    guard_vector_allocation!(lw, p.op.tag, p.allocation, ops)
    op = p.op
    if lw.unchecked[lw.current] && info(p.op).bounds_checked
        op = primop(:checked, false, nothing, op)
    elseif lw.ctx.exceptions && (p.guard !== nothing || info(p.op).heap_exception)
        op = recording_exception(lw, op)
    end
    return PrimRhs(op, ops)
end

function check_only(lw::Lowering, i)
    i < lw.nstmts && lw.code[i+1] isa Core.GotoIfNot && lw.code[i+1].cond == Core.SSAValue(i) || return false
    region = i+2:lw.code[i+1].dest-1
    mentions(@nospecialize(x), ids) =
        x isa Core.SSAValue ? x.id in ids :
        x isa Expr ? any(a -> mentions(a, ids), x.args) :
        x isa Core.GotoIfNot ? mentions(x.cond, ids) :
        x isa Core.ReturnNode ? isdefined(x, :val) && mentions(x.val, ids) :
        x isa Core.PiNode ? mentions(x.val, ids) : false
    for j in 1:lw.nstmts
        j in region && continue
        j != i + 1 && mentions(lw.code[j], i:i) && return false
        mentions(lw.code[j], region) && return false
        something(branch_target(lw.code[j]), 0) in region && return false
    end
    for j in region
        st = lw.code[j]
        (st === nothing || st isa LineNumberNode || st isa GlobalRef || st isa QuoteNode ||
         st isa Core.SlotNumber || st isa Core.SSAValue) && continue
        if st isa Core.GotoNode || st isa Core.GotoIfNot
            branch_target(st) in i+2:lw.code[i+1].dest || return false
            continue
        end
        st isa Expr && st.head === :call && !ismarker(lw, st) || return false
        effects = call_effects(lw, st)
        effects !== nothing && CC.is_removable_if_unused(effects) || return false
    end
    return true
end

function omitted_field(ctx, T, i)
    F = fieldtype(T, i)
    descriptor = Base.invoke_in_typeinf_world(Base.DataTypeFieldDesc, T)[i]
    descriptor.isforeign && unsupported("the foreign field layout of $T")
    if descriptor.isptr || (F isa DataType && !Base.invoke_in_typeinf_world(Base.datatype_pointerfree, F))
        return UNDEFINED
    end
    Base.invoke_in_typeinf_world(Base.issingletontype, F) && return literal(ctx, F.instance)
    junk = junk_model(F)
    junk === nothing || return junk
    inline_bits(F) || unsupported("omitted field $(fieldname(T, i)) of $T stores uninitialised inline bits")
    pure_view(ctx, F)
    return junk_layout(F, hint_type(ctx, F; pure = true))
end

function constructed_type(lw::Lowering, x::Expr)
    T = lattice(lw, x.args[1])
    T isa Core.Const && (plain_struct(T.val) || exception_struct(T.val)) || unsupported("construction of $(x.args[1])")
    return T.val
end

function rhs(lw::Lowering, @nospecialize(x), i)
    if x isa Core.PiNode
        return ArgRhs(operand(lw, x.val))
    elseif x isa Expr && x.head === :call
        return call(lw, argument(lw, x.args[1]), Any[argument(lw, a) for a in x.args[2:end]], i)
    elseif x isa Expr && x.head === :splatnew
        T = constructed_type(lw, x)
        fields = widened(lw, x.args[2])
        fields isa DataType && fields <: Tuple{fieldtypes(T)...} ||
            unsupported("construction of $T from $fields")
        Base.issingletontype(T) && return ArgRhs(literal(lw.ctx, T.instance))
        kind = ismutabletype(T) ? :newMutOfTuple : :structOfTuple
        return PrimRhs(primop(kind, struct_tag!(lw.ctx, T)), operand(lw, x.args[2]))
    elseif x isa Expr && x.head === :new
        T = constructed_type(lw, x)
        given = length(x.args) - 1
        given == fieldcount(T) || ismutabletype(T) || unsupported("partly initialised $T")
        Base.issingletontype(T) && return ArgRhs(literal(lw.ctx, T.instance))
        ops = Operand[operand(lw, a) for a in x.args[2:end]]
        omitted = Any[omitted_field(lw.ctx, T, k) for k in given+1:fieldcount(T)]
        if !all(o -> o isa Literal, omitted)
            layout = Tuple(o isa ModelType ? Some(o) : o.value isa UndefinedValue ? nothing :
                           unsupported("$T omits a singleton field together with inline bits") for o in omitted)
            return PrimRhs(primop(:newMutJunk, struct_tag!(lw.ctx, T), layout), ops)
        end
        append!(ops, omitted)
        kind = ismutabletype(T) ? :newMut : :struct
        return PrimRhs(primop(kind, struct_tag!(lw.ctx, T)), ops)
    elseif x isa Expr && x.head === :boundscheck
        lw.unchecked[i] && !(lw.fn.inbounds && check_only(lw, i)) &&
            unsupported("@boundscheck under @inbounds, where Julia may or may not run the check")
        return ArgRhs(Literal(true))
    elseif x isa Expr && x.head === :static_parameter
        return nothing
    elseif x isa Expr
        unsupported("`$(x.head)` expressions")
    end
    if !(x isa Core.SlotNumber || x isa Core.SSAValue) && lattice(lw, x) isa Core.Const
        v = lattice(lw, x).val
        (v isa Type || v isa Function || v isa Module || !representable(v)) && return nothing
    end
    return ArgRhs(operand(lw, x))
end

function scan(lw::Lowering, @nospecialize(x))
    x isa Core.SSAValue && (lw.used_ssa[x.id] = true)
    x isa Expr && foreach(a -> scan(lw, a), x.args)
    x isa Core.GotoIfNot && scan(lw, x.cond)
    x isa Core.ReturnNode && isdefined(x, :val) && scan(lw, x.val)
    x isa Core.PiNode && scan(lw, x.val)
end

function prepare!(lw::Lowering)
    lw.growth = GrowthAnalysis()
    lw.uses = [Int[] for _ in 1:lw.nstmts]
    lw.defs = [Int[] for _ in 1:lw.nstmts]
    lw.emitted = [PendingInstruction[] for _ in 1:lw.nstmts]
    lw.skipped = falses(lw.nstmts)
    lw.current = 0

    lw.pre = PendingInstruction[]
    lw.expansions = PendingBuiltin[]
    lw.ntemps = 0
    lw.labels = 0

    lw.catchable = false
    lw.contract = any(st -> marker_kind(lw.code, st) in (:requires, :ensures), lw.code)
    lw.claims = Set{Tuple{Module,Int}}()
    lw.used_ssa = falses(lw.nstmts)
    foreach(x -> scan(lw, x), lw.code)
    try_builders!(lw)
    lw.last_invariant = 0
    lw.allocated = Set{Int}()
    lw.first_target = minimum(lw.targets; init = lw.nstmts + 1)
    return lw
end

function try_builders!(lw::Lowering)
    lw.opaque_throws = BitSet()
    for (i, region) in lw.builders
        kept = try
            for j in region
                lw.current = j
                st = lw.code[j]
                st isa Core.NewvarNode && continue
                st isa Expr && st.head === :(=) ? rhs(lw, st.args[2], j) : rhs(lw, st, j)
            end
            true
        catch e
            e isa Unsupported || rethrow()
            false
        end
        empty!(lw.pre)
        if kept
            lw.dead[region] .= false
        else
            delete!(lw.builders, i)
            all(j -> nothrow(lw, lw.code[j]), region) || push!(lw.opaque_throws, i)
        end
    end
end

function lower_dead!(lw::Lowering, i, st)
    out = lw.emitted[i]
    if lw.ending[i] == Raises
        reraised = nothing
        if lw.ctx.exceptions
            value = raised_statement_value!(lw, i, st isa Core.Const ? st.val : st)
            append!(out, lw.pre)
            push!(out, SetVariable(newtemp(lw), store_exception(lw, value)))
            haskey(lw.rethrows, i) && (reraised = value)
        end
        push!(out, Raise(throw_class(lw, st), reraised))
    elseif lw.ending[i] == Fails && (i == 1 || lw.ending[i-1] != Fails || i in lw.targets)
        push!(out, Fail())
    end
end

function lower_annotation!(lw::Lowering, i, st, kind)
    lw.skipped[i] = true
    if kind === :modifies
        for a in st.args[2:end]
            a isa Core.SlotNumber && 2 <= a.id <= lw.fn.nargs ||
                unsupported("@modifies of something other than a parameter")
            push!(lw.fn.modifies, a.id)
        end
        return
    end
    text = marker_annotation(st.args[2])
    if kind === :requires || kind === :ensures
        push!(lw.claims, annotation_key(text))
        push!(kind === :requires ? lw.fn.requires : lw.fn.ensures, text.expression)
    elseif kind === :invariant
        push!(lw.fn.cuts, CutInfo(i, 0, text, nothing, Bool[], 0, Int[], Dict{Symbol,Int}()))
        push!(lw.emitted[i], CutMark(length(lw.fn.cuts)))
        lw.last_invariant = i
    elseif kind === :decreases
        if lw.last_invariant > 0 && all(k -> lw.code[k] isa GlobalRef, lw.last_invariant+1:i-1)
            lw.fn.cuts[end].decreases === nothing || unsupported("two @decreases for one @invariant")
            lw.fn.cuts[end].decreases = text
        elseif isempty(lw.fn.cuts)
            lw.fn.decreases === nothing || unsupported("two @decreases for one function")
            lw.fn.decreases = text
        else
            unsupported("@decreases must be at the top of a function or directly after an @invariant")
        end
    end
end

function lower_exception_value!(lw::Lowering, i, slot)
    lw.ctx.exceptions || throw(NeedExceptions())
    out = lw.emitted[i]
    t = newtemp(lw)
    result = ssavar(lw, i)
    push!(out, Unassign(result))
    slot === nothing || push!(out, Unassign(slotvar(slot)))
    push!(out, SetVariable(t, PrimRhs(primop(:isAssigned, 1), cell(lw))))
    done = newlabel(lw)
    push!(out, Jump(Variable(t), done))
    if slot === nothing
        push!(out, SetVariable(result, PrimRhs(primop(:getMut, 1), cell(lw))))
    else
        lw.fn.assigned[slot] += 1
        target = slotvar(slot)
        push!(out, SetVariable(target, PrimRhs(primop(:getMut, 1), cell(lw))))
        push!(lw.defs[i], target)
        lw.used_ssa[i] && push!(out, SetVariable(result, ArgRhs(Variable(target))))
    end
    push!(out, done)
    push!(lw.defs[i], result)
end

function record_slot_value!(lw::Lowering, i, target, source, r::Rhs)
    defs = lw.fn.stable_defs
    result = ssavar(lw, i)
    if haskey(defs, result)
        defs[target] = pop!(defs, result)
    elseif source isa Core.SSAValue && haskey(defs, ssavar(lw, source.id))
        defs[target] = StableDef(:id, [Variable(ssavar(lw, source.id))], false)
    elseif !(source isa Union{Expr,Core.SlotNumber,Core.SSAValue,Core.PiNode})
        value = lattice(lw, source)
        if representable_constant(value)
            defs[target] = StableDef(:id, [literal(lw.ctx, value.val)], false)
        end
    end
    if fresh_result(r) || (source isa Core.SSAValue && ssavar(lw, source.id) in lw.allocated)
        push!(lw.fn.fresh, target)
    end
end

function lower_value!(lw::Lowering, i, source, slot)
    if Meta.isexpr(source, :the_exception)
        lower_exception_value!(lw, i, slot)
        return
    end
    slot === nothing || (lw.fn.assigned[slot] += 1)
    r = try
        rhs(lw, source, i)
    catch e
        e isa Unsupported && leads_to_throw(lw, i) || rethrow()
        lw.ending[i] = Fails
        push!(lw.emitted[i], Fail())
        return
    end
    if r === nothing && slot !== nothing && !(source isa Union{Core.SlotNumber,Core.SSAValue})
        value = lw.ci.ssavaluetypes[i]
        if representable_constant(value) && value.val !== lw.ctx.mod
            r = ArgRhs(literal(lw.ctx, value.val))
        end
    end
    if r === nothing
        lw.skipped[i] = true
        return
    end
    result = ssavar(lw, i)
    target = slot === nothing ? result : slotvar(slot)
    if fresh_result(r)
        push!(lw.fn.storage.fresh, i)
        start = info(r.operation).growth_start
        start === :none || (lw.growth.allocations[i] = start === :empty)
    elseif r isa CallRhs
        lw.fn.storage.returned_by[i] = r.callee
    end
    if slot === nothing
        fresh_result(r) && push!(lw.allocated, result)
    else
        record_slot_value!(lw, i, target, source, r)
    end
    out = lw.emitted[i]
    append!(out, lw.pre)
    if r isa PrimRhs && info(r.operation).growth !== :none
        push!(out, VectorGrowth(target, r))
    else
        push!(out, SetVariable(target, r))
    end
    push!(lw.defs[i], target)
    if slot !== nothing && lw.used_ssa[i]
        push!(out, SetVariable(result, ArgRhs(Variable(target))))
        push!(lw.defs[i], result)
    end
end

function lower_statement!(lw::Lowering, i, st)
    out = lw.emitted[i]
    if st === nothing || st isa LineNumberNode ||
       (st isa Expr && st.head in (:meta, :line, :inbounds,
                                   :pop_exception, :globaldecl, :global))
        lw.skipped[i] = true
    elseif st isa Core.EnterNode
        push!(out, Enter(StatementTarget(st.catch_dest)))
    elseif Meta.isexpr(st, :leave)
        push!(out, Leave(count(a -> a !== nothing, st.args)))
    elseif st isa Core.GotoNode
        push!(out, Jump(nothing, StatementTarget(st.label)))
    elseif st isa Core.GotoIfNot
        cond = operand(lw, st.cond)
        append!(out, lw.pre)
        push!(out, Jump(cond, StatementTarget(st.dest)))
    elseif st isa Core.ReturnNode
        value = isdefined(st, :val) ? operand(lw, st.val) : nothing
        append!(out, lw.pre)
        push!(out, value === nothing ? Fail() : ReturnValue(value))
    elseif st isa Core.NewvarNode
        if i < lw.first_target && !any(k -> Meta.isexpr(lw.code[k], :(=)) && lw.code[k].args[1] == st.slot, 1:i-1)
            lw.skipped[i] = true
        else
            push!(out, Unassign(slotvar(st.slot.id)))
        end
    elseif (kind = marker_kind(lw.code, st)) !== nothing
        lower_annotation!(lw, i, st, kind)
    elseif Meta.isexpr(st, :(=)) && st.args[1] isa Core.SlotNumber
        lower_value!(lw, i, st.args[2], st.args[1].id)
    else
        lower_value!(lw, i, st, nothing)
    end
end

saved_exception(lw::Lowering, k) = get!(() -> newtemp(lw), lw.saved, k)

function save_exception!(lw::Lowering, i)
    for k in unique(values(lw.rethrows))
        lw.code[k].catch_dest == i || continue
        lw.ctx.exceptions || throw(NeedExceptions())
        out = lw.emitted[i]
        s = saved_exception(lw, k)
        t = newtemp(lw)
        done = newlabel(lw)
        push!(out, SetVariable(s, ArgRhs(UNDEFINED)),
              SetVariable(t, PrimRhs(primop(:isAssigned, 1), cell(lw))), Jump(Variable(t), done),
              SetVariable(s, PrimRhs(primop(:getMut, 1), cell(lw))), done)
        push!(lw.defs[i], s)
    end
end

function lower!(lw::Lowering)
    for (i, st) in pairs(lw.code)
        lw.current = i
        save_exception!(lw, i)
        lw.catchable = (!lw.contract || !isempty(something(lw.handlers[i], Int[]))) && !lw.unchecked[i]
        if lw.dead[i]
            lower_dead!(lw, i, st)
        else
            lower_statement!(lw, i, st)
            lw.effectful[i] && push!(lw.emitted[i], Fail())
        end
        empty!(lw.pre)
    end
    lw.fn.nvars = lw.nslots + lw.nstmts + lw.ntemps
    return lw
end

function stable_def(ctx::Context, fn::FnInfo, p::Primitive, args, consts, variable)
    reads = info(p.op).stable_read
    p.pure || reads || return nothing
    ops = Union{Literal,FormalArgument,Variable}[]
    for s in p.sel
        if s isa Literal
            push!(ops, s)
        elseif consts[s] !== nothing && representable(something(consts[s]))
            push!(ops, literal(ctx, something(consts[s])))
        elseif args[s] isa Core.SlotNumber && 2 <= args[s].id <= fn.nargs
            push!(ops, FormalArgument(args[s].id))
        elseif args[s] isa Core.SSAValue && haskey(fn.stable_defs, variable(args[s]))
            push!(ops, Variable(variable(args[s])))
        else
            return nothing
        end
    end
    return StableDef(p.op.tag, ops, reads)
end
