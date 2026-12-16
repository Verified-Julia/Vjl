# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

const MATRIX_TAG = 6
const MATRIX_HEADER_TAG = 7

matrix_dims_valid(r::Int64, c::Int64) =
    0 <= r < typemax(Int64) && 0 <= c < typemax(Int64) &&
    (r == 0 || c <= div(typemax(Int64), r))

matrix_coordinates(r::Int64, c::Int64, i::Int64, j::Int64) = 1 <= i <= r && 1 <= j <= c
matrix_dimension(r::Int64, c::Int64, d::Int64) = d == 1 ? r : d == 2 ? c : 1

function lower_matrix(lw::Lowering, kind::Symbol, args)
    if kind === :set
        a = first(args)
        push!(lw.fn.storage.writes, StorageAccess(:write, eltype(a.T), a.raw, "setindex!", lw.current))
    end
    if kind === :reshape && !matrix_type(args[1].T)
        record_matrix_access!(lw, :reshape, eltype(args[1].T), args[1].raw, "reshape")
    end
    ops = [a.op() for a in args]
    zero = Literal(Int64(0))
    one = Literal(Int64(1))
    field(a, i) = bind!(lw, PrimRhs(primop(:field, i), a))
    function helper(f, xs...)
        sig = Tuple{typeof(f), fill(Int64, length(xs))...}
        id = callee_id!(lw.ctx, sig)
        push!(lw.fn.callees, id)
        self = literal(lw.ctx, f)
        return bind!(lw, CallRhs(id, [self, xs...]))
    end
    function check(ok, exception; inbounds = false, value = nothing)
        guard!(lw, ok, inbounds && lw.unchecked[lw.current] ? nothing : exception; value)
    end
    times(x, y) = bind!(lw, PrimRhs(primop(:mul, Int64), x, y))
    plus(x, y) = bind!(lw, PrimRhs(primop(:add, Int64), x, y))
    at_most(x, y) = bind!(lw, PrimRhs(:le, x, y))
    if kind === :egal
        return PrimRhs(:egal, field(ops[1], 1), field(ops[2], 1))
    elseif kind === :reshape || kind === :fill
        a, r, c = ops
        check(helper(matrix_dims_valid, r, c), "ArgumentError";
              value = () -> exception_literal(ArgumentError, UNDEFINED))
        n = times(r, c)
        base = zero
        if kind === :reshape
            if matrix_type(args[1].T)
                len = times(field(a, 4), field(a, 5))
                storage = field(a, 2)
                base = field(a, 3)
            else
                len = bind!(lw, PrimRhs(:vecLength, a))
                storage = a
            end
            check(bind!(lw, PrimRhs(:eq, n, len)), "DimensionMismatch")
        else
            E = args[1].T
            guard_array_count!(lw, E, n)
            storage = bind!(lw, PrimRhs(primop(:vecFill, array_element_type(lw.ctx, E)), a, n))
        end
        header = bind!(lw, PrimRhs(primop(:newMut, MATRIX_HEADER_TAG)))
        return PrimRhs(primop(:struct, MATRIX_TAG), header, storage, base, r, c)
    end
    a = first(ops)
    r, c = field(a, 4), field(a, 5)
    kind === :size && return PrimRhs(:tuple, r, c)
    kind === :length && return PrimRhs(primop(:mul, Int64), r, c)
    if kind === :dimension
        d = ops[2]
        check(at_most(one, d), "BoundsError";
              value = () -> bind!(lw, exception_value(BoundsError, bind!(lw, PrimRhs(:tuple, r, c)), d)))
        return ArgRhs(helper(matrix_dimension, r, c, d))
    end
    storage, base = field(a, 2), field(a, 3)
    indices = kind === :get ? ops[2:end] : ops[3:end]
    i = first(indices)
    if length(indices) == 1
        len = times(r, c)
        lo = at_most(one, i)
        hi = at_most(i, len)
        check(bind!(lw, PrimRhs(:and, lo, hi)), "BoundsError"; inbounds = true, value = () -> bounds_error!(lw, i))
        k = plus(base, i)
    else
        j = indices[2]
        check(helper(matrix_coordinates, r, c, i, j), "BoundsError"; inbounds = true,
              value = () -> bounds_error!(lw, i, j))
        prev = bind!(lw, PrimRhs(primop(:sub, Int64), j, one))
        k = plus(base, plus(i, times(prev, r)))
    end
    kind === :get && return PrimRhs(:vecGet, storage, k)
    bind!(lw, PrimRhs(:vecSet, storage, ops[2], k))
    return ArgRhs(a)
end
