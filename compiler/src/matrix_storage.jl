# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function record_matrix_access!(lw, kind, element, raw, name)
    push!(lw.fn.storage.matrix_accesses, StorageAccess(kind, element, raw, name, lw.current))
end

function storage_elements!(found, T, vectors = false, model_fields = false, visited = Set{Any}())
    T in visited && return found
    push!(visited, T)
    type_argument(T) && return found
    model_fields || modelled(T) === nothing || return found
    descend(U) = storage_elements!(found, U, vectors, model_fields, visited)
    if matrix_type(T)
        vectors || push!(found, eltype(T))
    elseif T isa Union
        foreach(descend, Base.uniontypes(T))
    elseif T isa DataType && T <: Array
        vectors && T <: Vector && matrix_element(eltype(T)) && push!(found, eltype(T))
        descend(eltype(T))
    elseif T isa DataType && T <: Dict
        descend(keytype(T))
        descend(valtype(T))
    elseif T isa DataType && isconcretetype(T) && (T <: Tuple || plain_struct(T) || modelled(T) !== nothing)
        foreach(descend, fieldtypes(T))
    elseif T === Any || T isa UnionAll || T isa TypeVar || (T isa DataType && isabstracttype(T))
        push!(found, Any)
    end
    return found
end

function record_library_storage!(lw, spec, args)
    for model_fields in (false, true)
        record_library_storage!(lw, spec, args, model_fields)
    end
end

function record_library_storage!(lw, spec, args, model_fields)
    matrices = storage_elements!(Set{Type}(), spec.result, false, model_fields)
    vectors = storage_elements!(Set{Type}(), spec.result, true, model_fields)
    input_matrices = Set{Type}()
    for (name, a) in zip(spec.names, args)
        T = a.T
        storage_elements!(input_matrices, T, false, model_fields)
        passed = storage_elements!(Set{Type}(), T, true, model_fields)
        modified = name in spec.modifies
        if modified
            storage_elements!(matrices, T, false, model_fields)
            union!(vectors, passed)
        end
        for element in passed
            direct = T isa DataType && T <: Vector && matrix_element(eltype(T)) && eltype(T) === element
            raw = direct ? a.raw : nothing
            label = modified ? "@library @modifies $name" : "@library argument $name"
            record_matrix_access!(lw, model_fields ? :model_resize : :resize, element, raw, label)
        end
    end
    for T in input_matrices
        if T === Any
            union!(matrices, vectors)
        elseif T in vectors || Any in vectors
            push!(matrices, T)
        end
    end
    for T in matrices
        record_matrix_access!(lw, model_fields ? :model_reshape : :reshape, T, nothing, "@library")
    end
end

function directly_fresh(fn, x)
    x isa Core.PiNode && return directly_fresh(fn, x.val)
    x isa Core.SlotNumber && return x.id > fn.nargs && fn.assigned[x.id] == 1 && slotvar(x.id) in fn.fresh
    x isa Core.SSAValue || return false
    x.id in fn.storage.fresh && return true
    source = fn.ci.code[x.id]
    return source isa Core.SlotNumber && directly_fresh(fn, source)
end

storage_overlaps(types, element) = !isempty(types) && (element === Any || Any in types || element in types)

function check_matrix_storage(ctx, root)
    fn = ctx.fns[root + 1]
    fn.storage.checked_globals == length(ctx.globals) && return
    borrowed = (visible = Set{Type}(), all = Set{Type}())
    resized = Tuple{FnInfo,StorageAccess}[]
    for id in reachable_methods(ctx, root)
        callee = ctx.fns[id + 1]
        for w in callee.storage.writes
            w.kind === :resize && matrix_element(w.element) && push!(resized, (callee, w))
        end
        for a in callee.storage.matrix_accesses
            if a.kind in (:resize, :model_resize)
                push!(resized, (callee, a))
            else
                a.kind === :reshape && push!(borrowed.visible, a.element)
                push!(borrowed.all, a.element)
            end
        end
    end
    if !isempty(resized)
        external = (visible = Set{Type}(), all = Set{Type}())
        global_types = (Core.get_binding_type(g.mod, g.name) for g in ctx.globals if !is_exception_cell(ctx, g))
        for T in Iterators.flatten((fn.sig.parameters, global_types))
            storage_elements!(external.visible, T)
            storage_elements!(external.all, T, false, true)
        end
        for (callee, r) in resized
            scope = r.kind === :resize ? :all : :visible
            shares = storage_overlaps(borrowed[scope], r.element) ||
                     (storage_overlaps(external[scope], r.element) && !directly_fresh(callee, r.argument))
            shares || continue
            line = source_lines(callee, length(callee.ci.code))[r.statement]
            unsupported("in $(sig_string(fn.sig)): $(r.operation) at $(which(callee.sig).file):$line may resize a vector sharing storage with a fixed-shape matrix; Julia may retain or detach its backing storage")
        end
    end
    fn.storage.checked_globals = length(ctx.globals)
end
