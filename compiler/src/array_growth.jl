# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function overallocation_count(capacity::Int128)
    bits = 128 - leading_zeros(capacity)
    return capacity + 3 * (Int128(1) << (7 * bits ÷ 8)) + capacity ÷ 8
end

function growth_limit(capacity::Int, layout::Symbol)
    largest = Int128(typemax(Int) ÷ 5)
    if layout === :empty_push
        current = Int128(0)
        while current < largest
            next = max(current + 1, overallocation_count(current))
            next > capacity && break
            current = next
        end
        return Int(min(current, largest))
    end
    lo, hi = Int128(0), min(largest, Int128(capacity))
    while lo < hi
        length = (lo + hi + 1) ÷ 2
        required = layout === :contiguous ? length : length + (5 * length) ÷ 4
        if required ≤ capacity && overallocation_count(required - 1) ≤ capacity
            lo = length
        else
            hi = length - 1
        end
    end
    return Int(lo)
end

function vector_growth_op(tag, element, layout)
    limit = growth_limit(array_count_limit(element), layout)
    info(tag).growth === :element && return primop(tag, limit)
    delta = layout === :unknown ? typemax(Int) - array_count_limit(element, typemax(Int)-1) : limit
    return primop(tag, limit, delta)
end

growth_var(lw, x) = nothing
growth_var(lw, x::Core.SlotNumber) = slotvar(x.id)
growth_var(lw, x::Core.SSAValue) = ssavar(lw, x.id)
growth_var(lw, x::Core.PiNode) = growth_var(lw, x.val)

function record_growth_access!(lw, tag, args)
    info(tag).header === :none && return
    destination = growth_var(lw, first(args).raw)
    isnothing(destination) || (lw.growth.accesses[lw.current] = (tag, destination))
end

function growth_refs!(refs, lw, x)
    variable = growth_var(lw, x)
    if !isnothing(variable)
        push!(refs, variable)
    elseif x isa Expr
        foreach(a -> growth_refs!(refs, lw, a), x.args)
    elseif x isa Core.ReturnNode || x isa Core.UpsilonNode
        isdefined(x, :val) && growth_refs!(refs, lw, x.val)
    elseif x isa Core.GotoIfNot
        growth_refs!(refs, lw, x.cond)
    elseif x isa Union{Core.PhiNode,Core.PhiCNode}
        for i in eachindex(x.values)
            isassigned(x.values, i) && growth_refs!(refs, lw, x.values[i])
        end
    end
    return refs
end

function growth_reachable(successors, starts)
    seen = BitSet(starts)
    work = collect(starts)
    while !isempty(work)
        for i in successors[pop!(work)]
            i in seen && continue
            push!(seen, i)
            push!(work, i)
        end
    end
    return seen
end

function local_growth_layouts(lw, successors)
    layouts = Dict{Int,Symbol}()
    sources = Any[Meta.isexpr(st, :(=)) ? st.args[2] : st for st in lw.code]
    reads = [growth_refs!(Int[], lw, x) for x in sources]
    outputs = [Meta.isexpr(st, :(=)) && st.args[1] isa Core.SlotNumber ?
               (ssavar(lw, i), slotvar(st.args[1].id)) : (ssavar(lw, i),) for (i, st) in pairs(lw.code)]
    for (root, empty) in lw.growth.allocations
        aliases = BitSet(outputs[root])
        previous = -1
        while length(aliases) != previous
            previous = length(aliases)
            for (i, x) in pairs(sources)
                op, dest = get(lw.growth.accesses, i, (:none, -1))
                if something(growth_var(lw, x), -1) in aliases || (info(op).header === :result && dest in aliases)
                    union!(aliases, outputs[i])
                end
            end
        end
        any(v -> v < lw.nslots && (v < lw.fn.nargs || lw.fn.assigned[v+1] != 1), aliases) && continue
        escapes, bulk = Int[], Int[]
        for (i, x) in pairs(sources)
            count(v -> v in aliases, reads[i]) == 0 && !any(v -> v in aliases, lw.uses[i]) && continue
            (x isa Core.ReturnNode || something(growth_var(lw, x), -1) in aliases) && continue
            op, dest = get(lw.growth.accesses, i, (:none, -1))
            if i in lw.growth.dynamic || !(dest in aliases) || count(v -> v in aliases, reads[i]) != 1
                push!(escapes, i)
            elseif info(op).growth === :bulk
                push!(bulk, i)
            end
        end
        escaped = growth_reachable(successors, escapes)
        appended = growth_reachable(successors, bulk)
        for i in keys(lw.growth.calls)
            _, dest = get(lw.growth.accesses, i, (:none, -1))
            dest in aliases && !(i in escaped) || continue
            layouts[i] = empty && !(i in appended) ? :empty_push : :contiguous
        end
    end
    return layouts
end

function finish_vector_growth!(lw, successors)
    isempty(lw.growth.calls) && return
    layouts = local_growth_layouts(lw, successors)
    for (i, call) in lw.growth.calls
        layout = get(layouts, i, :unknown)
        lw.current = i
        for (j, instruction) in pairs(lw.emitted[i])
            instruction isa VectorGrowth || continue
            tag = instruction.rhs.operation.tag
            op = vector_growth_op(tag, call.element, layout)
            select_evidence!(lw, :method, call.f, call.signature, call.result, call.operands, op)
            rhs = PrimRhs(op, instruction.rhs.operands)
            lw.emitted[i][j] = SetVariable(instruction.target, rhs)
        end
    end
end
