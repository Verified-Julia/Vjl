# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function keep_at(lw::Lowering, i)
    keep = falses(lw.fn.nvars)
    for v in lw.live_in[i]
        keep[v+1] = true
    end

    for s in 2:lw.fn.nargs
        lw.fn.assigned[s] == 1 && (keep[slotvar(s)+1] = true)
    end
    Base.issingletontype(lw.fn.sig.parameters[1]) || (keep[1] = true)
    return collect(keep)
end

function layout!(lw::Lowering)
    fn = lw.fn
    succs = successors(lw)
    finish_vector_growth!(lw, succs)
    add_invariant_uses!(lw, succs)
    lw.live_in = live_variables(lw, succs)
    for cut in fn.cuts
        cut.keep = keep_at(lw, cut.stmt)
    end
    add_loop_heads!(lw)
    labels, heads = place_instructions!(lw)
    assign_phases!(fn, succs)
    fn.loops = find_loops(fn, lw.ci, lw.nslots)
    phases = cut_phases(Int[h.stmt for h in heads], succs)
    fn.heads = [merge(h, (phase = p,)) for (h, p) in zip(heads, phases)]
    record_expansions!(lw, labels)
    return fn
end

function successors(lw::Lowering)
    succs = [Int[] for _ in 1:lw.nstmts]
    for i in 1:lw.nstmts
        st = lw.code[i]
        stack = something(lw.handlers[i], Int[])
        isempty(stack) || push!(succs[i], stack[1])
        lw.ending[i] == Continues || continue
        if st isa Core.GotoNode
            push!(succs[i], st.label)
        elseif st isa Core.GotoIfNot
            push!(succs[i], i + 1, st.dest)
        elseif st isa Core.EnterNode
            push!(succs[i], i + 1, st.catch_dest)
        elseif !(st isa Core.ReturnNode) && i < lw.nstmts
            push!(succs[i], i + 1)
        end
    end
    return succs
end

function assigned_slots(lw::Lowering, succs)
    slots = BitSet(slotvar(s) for s in 1:lw.nslots)
    preds = [Int[] for _ in 1:lw.nstmts]
    for i in 1:lw.nstmts, s in succs[i]
        push!(preds[s], i)
    end
    entry = BitSet(slotvar(s) for s in 1:lw.fn.nargs)
    assigned = [copy(slots) for _ in 1:lw.nstmts]
    assigned[1] = copy(entry)
    out(p) = intersect!(union(assigned[p], lw.defs[p]), slots)
    changed = true
    while changed
        changed = false
        for i in 2:lw.nstmts
            isempty(preds[i]) && continue
            here = reduce(intersect!, (out(p) for p in preds[i]))
            if here != assigned[i]
                assigned[i] = here
                changed = true
            end
        end
    end
    return assigned
end

function add_invariant_uses!(lw::Lowering, succs)
    assigned = nothing
    for cut in lw.fn.cuts
        syms = free_symbols(cut.invariant.expression)
        cut.decreases === nothing || free_symbols(cut.decreases.expression, Set{Symbol}(), syms)
        for sym in syms
            slots = [s for s in 2:lw.nslots if lw.ci.slotnames[s] === sym]
            if length(slots) > 1
                assigned === nothing && (assigned = assigned_slots(lw, succs))
                slots = filter(s -> slotvar(s) in assigned[cut.stmt], slots)
                any(s -> s > lw.fn.nargs, slots) && filter!(s -> s > lw.fn.nargs, slots)
                length(slots) == 1 || unsupported("the @invariant at $(cut.invariant.source.file):$(cut.invariant.source.line) " *
                    "names `$sym`, which is more than one local variable there; rename one of them")
                cut.slots[sym] = only(slots)
            end
            foreach(s -> push!(lw.uses[cut.stmt], slotvar(s)), slots)
        end
    end
end

function live_variables(lw::Lowering, succs)
    live_in = [BitSet() for _ in 1:lw.nstmts]
    changed = true
    while changed
        changed = false
        for i in lw.nstmts:-1:1
            live = BitSet()
            for s in succs[i]
                union!(live, live_in[s])
            end
            setdiff!(live, lw.defs[i])
            union!(live, lw.uses[i])
            if live != live_in[i]
                live_in[i] = live
                changed = true
            end
        end
    end
    return live_in
end

function add_loop_heads!(lw::Lowering)
    fn = lw.fn
    heads = Set(s.target.index for i in 1:lw.nstmts for s in lw.emitted[i]
                if s isa Jump{StatementTarget} && s.target.index <= i && !any(c -> s.target.index <= c.stmt <= i, fn.cuts))
    for t in heads
        pushfirst!(lw.emitted[t], LoopHead(keep_at(lw, t)))
    end
end

function place_instructions!(lw::Lowering)
    fn = lw.fn
    start = zeros(Int, lw.nstmts + 1)
    labels = Dict{Label,Int}()
    pc = 0
    for i in 1:lw.nstmts
        start[i] = pc
        for s in lw.emitted[i]
            s isa Label ? (labels[s] = pc) : (pc += 1)
        end
    end
    start[lw.nstmts+1] = pc
    lines = source_lines(fn, lw.nstmts)
    heads = NamedTuple[]
    for i in 1:lw.nstmts
        location = SourceLocation(i, lines[i])
        for s in lw.emitted[i]
            s isa Label && continue
            pc = length(fn.code)
            instruction = if s isa Jump
                target = s.target isa Label ? labels[s.target] : start[s.target.index]
                Jump(s.cond, ProgramCounter(target))
            elseif s isa Enter
                Enter(ProgramCounter(start[s.target.index]))
            elseif s isa Unassign
                keep = trues(fn.nvars)
                keep[s.variable+1] = false
                Cut(keep)
            elseif s isa Union{LoopHead,CutMark}
                handlers = [start[h] for h in something(lw.handlers[i], Int[])]
                keep = if s isa CutMark
                    cut = fn.cuts[s.index]
                    cut.pc, cut.handlers = pc, handlers
                    cut.keep
                else
                    s.keep
                end
                push!(heads, (; pc, stmt = i, keep, handlers, line = lines[i]))
                Cut(keep)
            else
                s
            end
            push!(fn.code, LocatedInstruction(instruction, location))
        end
    end
    isempty(fn.code) && push!(fn.code, LocatedInstruction(Fail(), SourceLocation(0, 0)))
    return labels, heads
end

function record_expansions!(lw::Lowering, labels)
    fn = lw.fn
    for pending in lw.expansions
        e = pending.expansion
        haskey(labels, e.first) && haskey(labels, e.after) || continue
        after = labels[e.after]
        node = get(fn.code, after+1, nothing)
        output = if node !== nothing && node.source !== nothing && node.source.stmt == e.statement &&
                    node.instruction isa SetVariable
            node.instruction
        end
        op = BuiltinExpansion(e.kind, e.caller, e.statement, ProgramCounter(labels[e.first]),
                              ProgramCounter(after), output)
        select_evidence!(lw, :builtin, pending.callee, pending.signature, pending.inferred,
                         pending.operands, op; statement = e.statement)
    end
end

function source_lines(fn::FnInfo, nstmts)
    try
        src = only(Base.code_typed_by_type(fn.sig; optimize = false, debuginfo = :source))[1]
        if length(src.code) == nstmts
            return [max(0, Int(Base.IRShow.getdebugidx(src.debuginfo, i)[1])) for i in 1:nstmts]
        end
    catch
    end
    return zeros(Int, nstmts)
end

function assign_phases!(fn::FnInfo, succs)
    for (cut, phase) in zip(fn.cuts, cut_phases(Int[cut.stmt for cut in fn.cuts], succs))
        cut.phase = phase
    end
end

function cut_phases(stmts::Vector{Int}, succs)
    n = length(stmts)
    phase = zeros(Int, n)
    n == 0 && return phase
    at = Dict(s => k for (k, s) in enumerate(stmts))
    edges = [Int[] for _ in 1:n]
    for (k, s) in enumerate(stmts)
        seen = Set{Int}()
        stack = copy(succs[s])
        while !isempty(stack)
            i = pop!(stack)
            i in seen && continue
            push!(seen, i)
            if haskey(at, i)
                at[i] in edges[k] || push!(edges[k], at[i])
            else
                append!(stack, succs[i])
            end
        end
    end
    for (k, component) in enumerate(strong_components(edges)), c in component
        phase[c] = k - 1
    end
    return phase
end

function strong_components(edges::Vector{Vector{Int}})
    n = length(edges)
    index = zeros(Int, n)
    low = zeros(Int, n)
    onstack = falses(n)
    stack = Int[]
    components = Vector{Int}[]
    counter = Ref(0)
    function visit(v)
        index[v] = low[v] = (counter[] += 1)
        push!(stack, v)
        onstack[v] = true
        for w in edges[v]
            if index[w] == 0
                visit(w)
                low[v] = min(low[v], low[w])
            elseif onstack[w]
                low[v] = min(low[v], index[w])
            end
        end
        if low[v] == index[v]
            component = Int[]
            while true
                w = pop!(stack)
                onstack[w] = false
                push!(component, w)
                w == v && break
            end
            push!(components, component)
        end
    end
    for v in 1:n
        index[v] == 0 && visit(v)
    end
    return components
end

function find_loops(fn::FnInfo, ci, nslots)
    code = ci.code
    iterables = Dict{Int,Any}()
    for st in code
        st isa Expr && st.head === :(=) && st.args[1] isa Core.SlotNumber || continue
        r = st.args[2]
        r isa Expr && r.head === :call && length(r.args) >= 2 || continue
        f = r.args[1]
        f isa GlobalRef && f.name === :iterate && f.mod === Base || continue
        iterables[st.args[1].id] = r.args[2]
    end
    reads = Dict{Int,Int}()
    for (i, st) in enumerate(code)
        st isa Core.SlotNumber && haskey(iterables, st.id) && (reads[i] = st.id)
    end
    loops = Dict{Int,Dict{Symbol,Any}}()
    projection(r) = r isa Expr && r.head === :call && length(r.args) == 3 &&
                    r.args[1] == GlobalRef(Core, :getfield) && r.args[2] isa Core.SSAValue &&
                    haskey(reads, r.args[2].id) ? (reads[r.args[2].id], r.args[3]) : nothing
    for (i, st) in enumerate(code)
        if st isa Expr && st.head === :(=) && st.args[1] isa Core.SlotNumber
            p = projection(st.args[2])
            p !== nothing && p[2] == 1 &&
                (get!(loops, p[1], Dict{Symbol,Any}())[:item] = st.args[1].id)
        else
            p = projection(st)
            p !== nothing && p[2] == 2 &&
                (get!(loops, p[1], Dict{Symbol,Any}())[:state] = nslots + i - 1)
        end
    end
    found = NamedTuple[]
    for (slot, loop) in loops
        haskey(loop, :item) && haskey(loop, :state) || continue
        it = iterables[slot]
        itervar = it isa Core.SSAValue ? nslots + it.id - 1 : it isa Core.SlotNumber ? it.id - 1 : -1
        itertype = it isa Core.SSAValue ? CC.widenconst(ci.ssavaluetypes[it.id]) :
                   it isa Core.SlotNumber ? CC.widenconst(ci.slottypes[it.id]) : Any
        push!(found, (item = loop[:item], state = loop[:state], iter = itervar, itertype = itertype, next = slot - 1))
    end
    return found
end
