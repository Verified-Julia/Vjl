# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function record_array_write!(lw, tag, args, selection)
    i = info(tag)
    i.storage === :none && return
    a = args[first(selection)]
    push!(lw.fn.storage.writes, StorageAccess(i.storage, eltype(a.T), a.raw, i.julia_name, lw.current))
end

function storage_count(@nospecialize(T), ancestors = ())
    type_argument(T) && return 0
    T in ancestors && return 2
    descend(U) = storage_count(U, (ancestors..., T))
    model = modelled(T)
    model === nothing || return descend(CURRENT_MODELS[][model][2])
    T isa DataType && isbitstype(T) && return 0
    T isa Union && return max(descend(T.a), descend(T.b))
    if T isa UnionAll || T isa TypeVar || (T isa DataType && isabstracttype(T))
        return 2
    elseif T isa DataType && T <: Union{Array,Core.GenericMemory}
        return 1 + min(1, descend(eltype(T)))
    elseif T isa DataType && T <: Core.GenericMemoryRef
        return descend(fieldtype(T, :mem))
    elseif T isa DataType && T <: Dict
        return 1 + min(1, descend(keytype(T)) + descend(valtype(T)))
    elseif T isa DataType && isconcretetype(T) && (T <: Tuple || plain_struct(T))
        n = 0
        for U in fieldtypes(T)
            n += descend(U)
            n >= 2 && return 2
        end
        return n
    end
    return 0
end

function record_array_library!(lw, spec, args)
    lw.fn.storage.library_exposes_storage |= storage_count(spec.result) > 0
    for (name, a) in zip(spec.names, args)
        name in spec.modifies || continue
        storage_count(a.T) > 0 || continue
        direct = a.T isa DataType && a.T <: Union{Array,Dict}
        lw.fn.storage.library_exposes_storage = true
        raw = direct ? a.raw : nothing
        push!(lw.fn.storage.writes, StorageAccess(:resize, Any, raw, "@library @modifies $name", lw.current))
    end
end

const StorageNode = Tuple{Int,Int}
const EXTERNAL_STORAGE = (-1, 0)

storage_node(f, x) = EXTERNAL_STORAGE
storage_node(f, x::Core.SSAValue) = (f, x.id)
storage_node(f, x::Core.SlotNumber) = (f, -x.id)
storage_node(f, x::Core.PiNode) = storage_node(f, x.val)

function storage_flows!(edges, fn)
    edge(a, b) = push!(get!(Vector{StorageNode}, edges, a), b)
    for (i, statement) in pairs(fn.ci.code)
        target = (fn.id, i)
        if statement isa Core.ReturnNode
            isdefined(statement, :val) && edge(storage_node(fn.id, statement.val), (fn.id, 0))
            continue
        end
        source = statement
        if Meta.isexpr(statement, :(=)) && first(statement.args) isa Core.SlotNumber
            edge(target, storage_node(fn.id, first(statement.args)))
            source = statement.args[2]
        end
        i in fn.storage.fresh && continue
        callee = get(fn.storage.returned_by, i, nothing)
        origin = isnothing(callee) ? storage_node(fn.id, source) : (callee, 0)
        edge(origin, target)
    end
    for (callee, args) in fn.storage.calls, (i, arg) in pairs(args)
        edge(storage_node(fn.id, arg), (callee, -i))
    end
end

function storage_reachable(edges, pending)
    reachable = Set{StorageNode}()
    while !isempty(pending)
        node = pop!(pending)
        node in reachable && continue
        push!(reachable, node)
        append!(pending, get(edges, node, ()))
    end
    return reachable
end

function check_array_storage(ctx, entry)
    visited = reachable_methods(ctx, entry.id)
    writes = Tuple{FnInfo,StorageAccess}[]
    library_exposes_storage = false
    for id in visited
        fn = ctx.fns[id + 1]
        append!(writes, ((fn, w) for w in fn.storage.writes))
        library_exposes_storage |= fn.storage.library_exposes_storage
    end
    isempty(writes) && return
    counts = map(storage_count, entry.sig.parameters)
    globals = sum((storage_count(Core.get_binding_type(g.mod, g.name)) for g in ctx.globals
                   if !is_exception_cell(ctx, g)); init = 0)
    possible_overlap = sum(counts) + globals >= 2
    unlisted = StorageNode[(entry.id, -i) for (i, n) in pairs(counts) if n > 0 && !(i in entry.modifies)]
    check_resize = !isempty(unlisted) || globals > 0
    if !(possible_overlap || library_exposes_storage || (check_resize && any(p -> last(p).kind === :resize, writes)))
        return
    end
    edges = Dict{StorageNode,Vector{StorageNode}}()
    for id in visited
        storage_flows!(edges, ctx.fns[id + 1])
    end
    external = storage_reachable(edges, StorageNode[EXTERNAL_STORAGE; [(entry.id, -i) for i in 1:entry.nargs]])
    unlisted_storage = storage_reachable(edges, push!(unlisted, EXTERNAL_STORAGE))
    for (fn, w) in writes
        node = storage_node(fn.id, w.argument)
        shared = library_exposes_storage || (possible_overlap && node in external)
        resized = w.kind === :resize && check_resize && node in unlisted_storage
        shared || resized || continue
        line = source_lines(fn, length(fn.ci.code))[w.statement]
        why = shared ? "can write storage shared by distinct Julia array headers whose contents may change together" :
                       "can resize an unlisted input buffer and leave its backing storage changed after restoring its logical elements"
        unsupported("in $(sig_string(entry.sig)): $(w.operation) at $(which(fn.sig).file):$line $why")
    end
end
