# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

mutable struct Lowering
    ctx::Context
    fn::FnInfo
    ci::Any
    code::Vector{Any}
    nstmts::Int
    nslots::Int
    targets::Set{Int}
    unchecked::Vector{Bool}
    dead::BitVector
    ending::Vector{Ending}
    effectful::BitVector
    builders::Dict{Int,UnitRange{Int}}
    opaque_throws::BitSet
    handlers::Vector{Union{Nothing,Vector{Int}}}
    rethrows::Dict{Int,Int}
    scoped_rethrows::BitSet
    saved::Dict{Int,Int}
    uses::Vector{Vector{Int}}
    defs::Vector{Vector{Int}}
    emitted::Vector{Vector{PendingInstruction}}
    skipped::BitVector
    current::Int
    pre::Vector{PendingInstruction}
    expansions::Vector{PendingBuiltin}
    ntemps::Int
    labels::Int
    catchable::Bool
    contract::Bool
    claims::Set{Tuple{Module,Int}}
    used_ssa::BitVector
    allocated::Set{Int}
    growth::GrowthAnalysis
    last_invariant::Int
    first_target::Int
    live_in::Vector{BitSet}
    Lowering(ctx, fn, ci) = new(ctx, fn, ci, ci.code, length(ci.code), length(ci.slotnames))
end

function Lowering(ctx::Context, fn::FnInfo)
    typed = Base.code_typed_by_type(fn.sig; optimize = false)
    length(typed) == 1 || unsupported("the call does not resolve to one method")
    ci, rettype = typed[1]
    method = which(fn.sig)
    lw = Lowering(ctx, fn, ci)
    fn.ci, fn.rettype, fn.nargs, fn.nvars = ci, rettype, Int(method.nargs), lw.nslots + lw.nstmts
    fn.user = in_program(ctx, parentmodule(method))
    fn.assigned = zeros(Int, lw.nslots)
    fn.assigned[1:fn.nargs] .= 1
    return lw
end

slotvar(s) = s - 1
ssavar(lw::Lowering, i) = lw.nslots + i - 1
lattice(lw::Lowering, @nospecialize(x)) =
    x isa Core.SSAValue ? lw.ci.ssavaluetypes[x.id] :
    x isa Core.SlotNumber ? lw.ci.slottypes[x.id] :
    x isa GlobalRef ? (isdefined(x.mod, x.name) && isconst(x.mod, x.name) ?
                       Core.Const(getglobal(x.mod, x.name)) :
                       Core.get_binding_type(x.mod, x.name)) :
    x isa QuoteNode ? Core.Const(x.value) : Core.Const(x)
widened(lw::Lowering, @nospecialize(x)) = CC.widenconst(lattice(lw, x))
transfers(st) = st isa Core.GotoNode || st isa Core.GotoIfNot || st isa Core.ReturnNode ||
                st isa Core.EnterNode
ismarker(lw::Lowering, st) = marker_kind(lw.code, st) !== nothing

function call_effects(lw::Lowering, st)
    st isa Expr && st.head === :call || return nothing
    f = lattice(lw, st.args[1])
    f isa Core.Const || return nothing
    ats = Any[widened(lw, a) for a in st.args[2:end]]
    return try
        Base.infer_effects(f.val, Tuple{ats...})
    catch
        nothing
    end
end

function called(lw::Lowering, @nospecialize(x))
    f = lattice(lw, x)
    f isa Core.Const && return Some{Any}(f.val)
    if x isa Core.SSAValue && lw.code[x.id] isa GlobalRef
        f = lattice(lw, lw.code[x.id])
        f isa Core.Const && return Some{Any}(f.val)
    end
    return nothing
end

function rethrown(lw::Lowering, @nospecialize(st))
    Meta.isexpr(st, :(=)) && (st = st.args[2])
    st isa Expr && st.head === :call && 1 <= length(st.args) <= 2 || return false
    f = called(lw, st.args[1])
    return f !== nothing && something(f) === rethrow
end

function raises(lw::Lowering, st)
    rethrown(lw, st) && return true
    st isa Expr && st.head === :call || return false
    f = lattice(lw, st.args[1])
    f isa Core.Const && f.val === Core.throw && return true
    effects = call_effects(lw, st)
    return effects !== nothing && CC.is_terminates(effects)
end

function nothrow(lw::Lowering, st)
    st isa Expr || return !(st isa GlobalRef)
    st.head === :(=) && return nothrow(lw, st.args[2])
    st.head === :new && return true
    effects = call_effects(lw, st)
    return effects !== nothing && CC.is_nothrow(effects)
end

function harmless(lw::Lowering, st)
    st isa Expr || return !(st isa Core.NewvarNode)
    st.head === :new && return true
    effects = call_effects(lw, st)
    return effects !== nothing && CC.is_effect_free(effects) && CC.is_terminates(effects)
end

function thrown(lw::Lowering, st)
    rethrown(lw, st) && Meta.isexpr(st, :(=)) && (st = st.args[2])
    st isa Expr && st.head === :call && length(st.args) == 2 || return nothing
    rethrown(lw, st) && return st.args[2]
    f = lattice(lw, st.args[1])
    return f isa Core.Const && f.val === Core.throw ? st.args[2] : nothing
end

function leads_to_throw(lw::Lowering, i)
    for j in i+1:lw.nstmts
        st = lw.code[j]
        thrown(lw, st) !== nothing && return true
        (transfers(st) || ismarker(lw, st)) && break
    end
    return false
end

branch_target(@nospecialize(st)) =
    st isa Core.GotoNode ? st.label : st isa Core.GotoIfNot ? st.dest : st isa Core.EnterNode ? st.catch_dest : nothing

function analyse!(lw::Lowering)
    any(st -> Meta.isexpr(st, :loopinfo), lw.code) &&
        unsupported("a loop with optimiser hints such as @simd, which let Julia reorder its floating-point operations")
    any(st -> Meta.isexpr(st, :aliasscope), lw.code) &&
        unsupported("@aliasscope, which lets Julia move reads through a Const array past writes to its storage")
    which(lw.fn.sig).isva && any(st -> marker_kind(lw.code, st) in (:requires, :ensures), lw.code) &&
        unsupported("a contract on a method with varargs")
    lw.targets = Set{Int}(t for t in map(branch_target, lw.code) if t !== nothing)
    lw.unchecked = [lw.fn.inbounds || (lw.ci.ssaflags[i] & CC.IR_FLAG_INBOUNDS) != 0 for i in 1:lw.nstmts]
    mark_endings!(lw)
    handler_stacks!(lw)
    caught!(lw)
    return lw
end

fails_after_effects(lw::Lowering, st) =
    raises(lw, st) && thrown(lw, st) === nothing && !rethrown(lw, st) && !CC.is_effect_free(call_effects(lw, st))

function mark_endings!(lw::Lowering)
    lw.dead = falses(lw.nstmts)
    lw.ending = fill(Continues, lw.nstmts)
    lw.effectful = falses(lw.nstmts)
    lw.builders = Dict{Int,UnitRange{Int}}()
    for i in 1:lw.nstmts
        lw.ci.ssavaluetypes[i] === Union{} || continue
        st = lw.code[i]
        st isa Core.Const && (st = st.val)
        if fails_after_effects(lw, st)
            lw.ending[i] = Fails
            lw.effectful[i] = true
            continue
        end
        lw.dead[i] = true
        lw.ending[i] = raises(lw, st) && !lw.fn.inbounds ? Raises : Fails
        transfers(lw.code[i]) && continue
        j = kill_preceding!(lw, i)
        lw.ctx.exceptions && (lw.ending[i] == Raises || thrown(lw, st) !== nothing) && j < i &&
            (lw.builders[i] = j:i-1)
    end
end

function kill_preceding!(lw::Lowering, i)
    j = i
    while j > 1 && !(j in lw.targets) && !transfers(lw.code[j-1]) && !ismarker(lw, lw.code[j-1]) &&
              !lw.dead[j-1] && harmless(lw, lw.code[j-1])
        j -= 1
        lw.dead[j] = true
    end
    return j
end

function handler_stacks!(lw::Lowering)
    lw.handlers = Vector{Union{Nothing,Vector{Int}}}(nothing, lw.nstmts)
    work = Tuple{Int,Vector{Int}}[(1, Int[])]
    while !isempty(work)
        i, stack = pop!(work)
        (i > lw.nstmts || lw.handlers[i] !== nothing) && continue
        lw.handlers[i] = stack
        st = lw.code[i]
        if st isa Core.GotoNode
            push!(work, (st.label, stack))
        elseif st isa Core.GotoIfNot
            push!(work, (i + 1, stack), (st.dest, stack))
        elseif st isa Core.EnterNode
            push!(work, (i + 1, [st.catch_dest; stack]), (st.catch_dest, stack))
        elseif st isa Expr && st.head === :leave
            push!(work, (i + 1, stack[count(a -> a !== nothing, st.args)+1:end]))
        elseif !(st isa Core.ReturnNode)
            push!(work, (i + 1, stack))
        end
    end
end

function caught!(lw::Lowering)
    lw.rethrows = Dict{Int,Int}()
    lw.scoped_rethrows = BitSet()
    lw.saved = Dict{Int,Int}()
    caught = Vector{Union{Nothing,Vector{Int}}}(nothing, lw.nstmts)
    work = Tuple{Int,Vector{Int}}[(1, Int[])]
    while !isempty(work)
        i, stack = pop!(work)
        i > lw.nstmts && continue
        if caught[i] !== nothing
            caught[i] == stack || unsupported("exception handlers nested differently on two paths to one statement")
            continue
        end
        caught[i] = stack
        st = lw.code[i]
        if lw.ci.ssavaluetypes[i] === Union{}
            continue
        elseif st isa Core.GotoNode
            push!(work, (st.label, stack))
        elseif st isa Core.GotoIfNot
            push!(work, (i + 1, stack), (st.dest, stack))
        elseif st isa Core.EnterNode
            push!(work, (i + 1, stack), (st.catch_dest, [i; stack]))
        elseif Meta.isexpr(st, :pop_exception)
            token = st.args[1]
            k = token isa Core.SSAValue ? findfirst(==(token.id), stack) : nothing
            k === nothing && unsupported("leaving an exception handler that is not active")
            push!(work, (i + 1, stack[k+1:end]))
        elseif !(st isa Core.ReturnNode)
            push!(work, (i + 1, stack))
        end
    end
    for i in 1:lw.nstmts
        st = lw.code[i]
        st isa Core.Const && (st = st.val)
        rethrown(lw, st) && caught[i] !== nothing && !isempty(caught[i]) || continue
        push!(lw.scoped_rethrows, i)
        thrown(lw, st) === nothing && (lw.rethrows[i] = first(caught[i]))
    end
end
