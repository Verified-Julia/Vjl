# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

matrix_shape(a) = size(a)
matrix_dim(a, d) = size(a, d)
matrix_len(a) = length(a)
matrix_get(a, i, j) = a[i, j]
matrix_linear(a, i) = a[i]
matrix_set(a, x, i, j) = setindex!(a, x, i, j)
matrix_setlinear(a, x, i) = setindex!(a, x, i)
matrix_fill(x, m, n) = fill(x, m, n)
matrix_reshape(v, m, n) = reshape(v, m, n)
matrix_same(a, b) = a === b

function shared_matrix(v, i, j, x)
    a = reshape(v, 2, 3)
    b = reshape(a, 3, 2)
    a[i, j] = x
    return (a, b, v, b[2, 2], a === b)
end

function shared_inputs(a, b, x)
    a[2, 2] = x
    return (b[1, 2], a, b)
end

function matrix_to_vector(a, v, x)
    a[2, 2] = x
    return (v[4], a, v)
end

function vector_to_matrix(v, a, x)
    v[4] = x
    return (a[2, 2], v, a)
end

function resize_fresh(a, x)
    v = [x]
    push!(v, x)
    return (pop!(v), a[1, 1], v)
end

function resize_other_type(v, w, x)
    a = reshape(v, 2, 2)
    push!(w, x)
    return (a, pop!(w), w)
end

function resize_with_fill(v, x)
    a = fill(x, 2, 2)
    pop!(v)
    return (a, v)
end

function caught_matrix(a, i, j)
    try
        a[1, 1] = 45
        a[i, j] = 99
        return (false, a)
    catch
        return (true, a)
    end
end

const CASES = Any[]
for T in (Int8, Int16, Int32, Int64, Int128, UInt8, UInt16, UInt32, UInt64, UInt128, Bool, Float64)
    v = T === Bool ? Bool[false, true, true, false, false, true] : T[1, 2, 3, 4, 5, 6]
    x = T(1)
    for (r, c) in ((0, 0), (0, 3), (2, 0), (2, 3), (3, 2))
        a = reshape(iszero(r * c) ? T[] : v, r, c)
        push!(CASES, (matrix_shape, (a,)), (matrix_len, (a,)), (matrix_fill, (x, r, c)))
        for d in (-1, 0, 1, 2, 3, 7)
            push!(CASES, (matrix_dim, (a, d)))
        end
        for (i, j) in ((0, 1), (1, 1), (r, c), (r + 1, 1), (1, c + 1))
            push!(CASES, (matrix_get, (a, i, j)), (matrix_set, (a, x, i, j)))
        end
        for i in (0, 1, r * c, r * c + 1)
            push!(CASES, (matrix_linear, (a, i)), (matrix_setlinear, (a, x, i)))
        end
    end
end
let v = collect(Int64, 1:6), e = Int64[]
    a, b = reshape(v, 2, 3), reshape(v, 3, 2)
    append!(CASES, [(shared_matrix, (v, 1, 3, 25)), (shared_inputs, (a, b, 25)),
                    (shared_inputs, (a, a, 17)), (matrix_same, (a, a)), (matrix_same, (a, b)),
                    (matrix_same, (a, reshape(a, 2, 3))),
                    (matrix_to_vector, (a, v, 41)), (vector_to_matrix, (v, a, 43))])
    for (i, j) in ((2, 1), (1, 3), (3, 1), (1, 4), (0, 1))
        push!(CASES, (caught_matrix, (a, i, j)))
    end
    for (m, n) in ((-1, 2), (0, 4), (2, 3), (3, 3), (0, typemax(Int64)), (typemax(Int64), 1))
        push!(CASES, (matrix_reshape, (v, m, n)), (matrix_reshape, (e, m, n)))
    end
end

let v = Int64[1, 2, 3, 4], w = UInt64[21]
    a = reshape(v, 2, 2)
    append!(CASES, [(resize_fresh, (a, 7)), (resize_other_type, (v, w, UInt64(9))),
                    (resize_with_fill, (v, 17))])
end

let v = Int64[1, 2, 3, 4]
    a = reshape(v, 2, 2)
    pop!(v)
    @assert (length(v), a[2, 2]) == (3, 4)
    push!(v, 9)
    @assert a[2, 2] == 9
    push!(v, 10)
    v[1] = 100
    @assert a[1, 1] == 1
end
