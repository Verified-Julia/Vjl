# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function array_element_bytes(@nospecialize(T))
    stride = Base.invoke_in_typeinf_world(Base.elsize, Vector{T})
    return stride + Base.invoke_in_typeinf_world(Base.isbitsunion, T)
end

array_count_limit(@nospecialize(T), byte_limit::Int = typemax(Int)-2) = div(byte_limit, max(1, array_element_bytes(T)))

function guard_array_count!(lw::Lowering, @nospecialize(T), n; certain = true)
    stride = max(1, array_element_bytes(T))
    same = div(typemax(Int)-2, stride) == div(typemax(Int)-1, stride)
    within(reserve) = bind!(lw, PrimRhs(:le, n, Literal(ArrayCountBound(reserve, stride))))
    value = () -> message_error(ArgumentError, MEMORY_SIZE)
    if certain && !same
        guard!(lw, within(1), "ArgumentError"; value)
    end
    guard!(lw, within(2), certain && same ? "ArgumentError" : nothing; value)
end

function guard_vector_allocation!(lw::Lowering, tag::Symbol, @nospecialize(E), ops)
    E === nothing && return
    if tag === :vecOf
        length(ops) <= array_count_limit(E) || unsupported("the vector literal exceeds Julia's array storage limit")
        return
    elseif tag in (:vecFill, :vecUndef, :vecJunk)
        return guard_array_count!(lw, E, last(ops))
    end
    if tag in (:vecCopy, :vecSlice, :vecReverse) && array_count_limit(E) == array_count_limit(E, typemax(Int)-1)
        return
    end
    len(r) = bind!(lw, PrimRhs(:vecLength, r))
    big(x) = bind!(lw, PrimRhs(:toBig, x))
    n = if tag === :vecSlice
        range = last(ops)
        first = bind!(lw, PrimRhs(primop(:field, 1), range))
        last_index = bind!(lw, PrimRhs(primop(:field, 2), range))
        difference = bind!(lw, PrimRhs(:bigSub, big(last_index), first))
        bind!(lw, PrimRhs(:bigAdd, difference, Literal(Int64(1))))
    elseif tag === :vecConcat
        bind!(lw, PrimRhs(:bigAdd, big(len(ops[1])), len(ops[2])))
    elseif tag in (:vecCopy, :vecReverse)
        len(only(ops))
    else
        unsupported("an allocation with unknown size for $tag")
    end
    return guard_array_count!(lw, E, n; certain = tag === :vecConcat)
end
