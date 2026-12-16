# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

import Mmap

include(joinpath(@__DIR__, "..", "..", "examples", "basics", "Swap.jl"))

len(v::Vector{Int64}) = length(v)
get(v::Vector{Int64}, i::Int64) = v[i]
set!(v::Vector{Int64}, x::Int64, i::Int64) = (v[i] = x; v)
push_one!(v::Vector{Int64}, x::Int64) = push!(v, x)
pop_one!(v::Vector{Int64}) = pop!(v)
empty_(v::Vector{Int64}) = isempty(v)
duplicate(v::Vector{Int64}) = copy(v)
last_index(v::Vector{Int64}) = lastindex(v)

function total(v::Vector{Int64})
    s = big(0)
    for x in v
        s += x
    end
    return s
end

function total_by_index(v::Vector{Int64})
    s = big(0)
    for i in eachindex(v)
        s += v[i]
    end
    return s
end

function reverse!_(v::Vector{Int64})
    i, j = 1, length(v)
    while i < j
        v[i], v[j] = v[j], v[i]
        i += 1
        j -= 1
    end
    return v
end

function squares(n::Int64)
    v = Int64[]
    for i in 1:n
        push!(v, i * i)
    end
    return v
end

function zeros_then_fill(n::Int64, x::Int64)
    v = zeros(Int64, n)
    for i in 1:n
        v[i] = x + i
    end
    return v
end

filled(x::Int64, n::Int64) = fill(x, n)
literal(a::Int64, b::Int64) = [a, b, a + b]
undef_then_set(n::Int64) = (v = Vector{Int64}(undef, n); for i in 1:n; v[i] = i; end; v)

function alias_write(a::Vector{Int64}, b::Vector{Int64})
    a[1] = 100
    return b[1]
end

function alias_grow(a::Vector{Int64}, b::Vector{Int64})
    push!(a, 7)
    return (a === b, a, b)
end

copy_is_fresh(v::Vector{Int64}) = (w = copy(v); w[1] = -1; v[1])
bools(v::Vector{Bool}) = (push!(v, !v[1]); v)
bigs(v::Vector{BigInt}, i::Int64) = v[i] * 2
pairs_(v::Vector{Tuple{Int64,Int64}}, i::Int64) = v[i][2]

const VS = [Int64[], Int64[5], Int64[1, 2, 3], Int64[-7, 0, 7, 14, typemax(Int64)]]
const CASES = Any[]
for v in VS
    push!(CASES, (len, (v,)), (empty_, (v,)), (duplicate, (v,)), (last_index, (v,)), (total, (v,)),
          (total_by_index, (v,)), (reverse!_, (v,)), (pop_one!, (v,)), (push_one!, (v, 9)),
          (copy_is_fresh, (v,)))
    for i in Int64[-1, 0, 1, 2, 3, 5, 6]
        push!(CASES, (get, (v, i)), (set!, (v, 42, i)))
    end
end
for n in Int64[-1, 0, 1, 4]
    push!(CASES, (squares, (n,)), (zeros_then_fill, (n, 10)), (filled, (7, n)), (undef_then_set, (n,)))
end
push!(CASES, (literal, (3, 4)), (bools, ([true, false],)), (bigs, (BigInt[1, big(10)^30], 2)),
      (pairs_, ([(1, 2), (3, 4)], 2)), (alias_write, ([1, 2], [3, 4])))
let shared = [1, 2]
    push!(CASES, (alias_write, (shared, shared)))
end
let m = reshape(Int64[11, 37], 1, 2)
    written, observer = vec(m), vec(m)
    @assert written !== observer
    swap!(written, 1, 2)
    @assert observer == Int64[37, 11]
end
let m = reshape(Int64[1, 2, 3, 4], 2, 2)
    a, b = vec(m), vec(m)
    @assert a isa Vector{Int64} && b isa Vector{Int64} && a !== b
    a[2] = 77
    @assert b[2] == m[2] == 77
    popfirst!(b)
    @assert length(a) == 4 && length(b) == 3
    b[1] = 45
    @assert a[2] == m[2] == 45

    rows = [a]
    saved = copy(rows)
    others = [b]
    @assert saved !== rows && saved[1] === rows[1] && others[1] !== rows[1]
    rows[1][2] = 81
    @assert saved[1][2] == others[1][1] == 81

    c = vec(m)
    empty!(c)
    @assert isempty(c) && !Base.mightalias(c, a)
    push!(c, 29)
    @assert a[1] == m[1] == 29
end
let words = Int64[1, 2, 3, 4]
    m = reshape(words, 2, 2)
    @assert m isa Matrix{Int64} && reinterpret(Int64, words) === words
    unsigned = reinterpret(UInt64, words)
    unsigned_matrix = reinterpret(reshape, UInt64, m)
    @assert unsigned isa AbstractVector{UInt64} && !(unsigned isa Vector)
    @assert unsigned_matrix isa AbstractMatrix{UInt64} && !(unsigned_matrix isa Matrix)
    unsigned[2] = 79
    @assert words[2] == m[2] == unsigned_matrix[2, 1] == 79
end
const STORAGE_GAPS = let matrix = reshape(Int64[1, 2, 3, 4], 2, 2)
    a, b = vec(matrix), vec(matrix)
    tail = vec(matrix)
    popfirst!(tail)
    empty = vec(matrix)
    empty!(empty)
    headers = "distinct vector headers"
    partial = "covers only part"
    [(headers, (a, b)), (headers, (a, tail)), (headers, (tail, a)), (headers, (empty, b)),
     (headers, ([a], [b])), (headers, (matrix, a, b)), (headers, (a, matrix, b)),
     (partial, (matrix, tail)), (partial, (tail, matrix)), (partial, (empty, matrix))]
end
let empty = Int64[]
    push!(CASES, (alias_grow, (empty, empty)), (alias_grow, (empty, Int64[])))
end
let a = Int64[4, 5]
    push!(CASES, (alias_grow, (a, copy(a))))
end

function record_sample_size!(sizes::Vector{Int64}, samples::Vector{Float64})
    push!(sizes, length(samples))
    return (sizes === samples, sizes, length(samples))
end
mktemp() do _, io
    write(io, zeros(UInt64, 4))
    seekstart(io)
    words = Mmap.mmap(io, Vector{Int64}, 4, 0)
    sizes = vec(reshape(words, 2, 2))
    samples = Mmap.mmap(io, Vector{Float64}, 4, 0)
    pop!(sizes)
    @assert sizes !== samples && reinterpret(UInt64, samples[end]) == 0
    same, result, count = record_sample_size!(sizes, samples)
    @assert !same && result === sizes && result[end] == count == 4
    @assert reinterpret(UInt64, samples[end]) == 4
end
for sizes in (Int64[], Int64[4]), samples in (Float64[], Float64[1.5, 0.0])
    push!(CASES, (record_sample_size!, (sizes, samples)))
end

first_(v::Vector{Int64}) = first(v)
last_(v::Vector{Int64}) = last(v)
size_(v::Vector{Int64}) = (size(v), size(v)[1])
reversed(v::Vector{Int64}) = (w = reverse(v); push!(w, 0); (v, w))
reverse_in_place(v::Vector{Int64}) = reverse!(v)
cleared(v::Vector{Int64}) = (empty!(v); length(v))
appended(v::Vector{Int64}, w::Vector{Int64}) = append!(v, w)
joined(v::Vector{Int64}, w::Vector{Int64}) = (u = vcat(v, w); push!(u, 1); (u, v, w))
summed(v::Vector{Int64}) = sum(v)
big_summed(v::Vector{BigInt}) = sum(v)
largest(v::Vector{Int64}) = maximum(v)
smallest(v::Vector{Int64}) = minimum(v)
contains_(x::Int64, v::Vector{Int64}) = x in v
equal_(v::Vector{Int64}, w::Vector{Int64}) = v == w
small_max(v::Vector{Int8}) = (maximum(v), minimum(v))
function largest_or(v::Vector{Int64}, d::Int64)
    try
        return maximum(v) + first(v)
    catch
        return d
    end
end
for v in VS
    push!(CASES, (first_, (v,)), (last_, (v,)), (size_, (v,)), (reversed, (v,)),
          (reverse_in_place, (v,)), (cleared, (v,)), (summed, (v,)), (largest, (v,)),
          (smallest, (v,)), (largest_or, (v, -5)))
    for w in VS
        push!(CASES, (appended, (v, w)), (joined, (v, w)), (equal_, (v, w)))
    end
    for x in Int64[0, 5, 7, -7]
        push!(CASES, (contains_, (x, v)))
    end
end
let shared = [1, 2, 3]
    push!(CASES, (appended, (shared, shared)), (equal_, (shared, shared)))
end
push!(CASES, (big_summed, (BigInt[],)), (big_summed, (BigInt[1, big(10)^30, -5],)),
      (small_max, (Int8[3, -128, 127],)), (summed, ([typemax(Int64), 1, 5],)))

reversed_unassigned(n::Int64) = (v = Vector{BigInt}(undef, n); length(reverse(v)))
reversed_unassigned!(n::Int64) = (v = Vector{BigInt}(undef, n); length(reverse!(v)))
typed_literal(a::Int64, b::Int64) = (w = Int64[a, b, a]; push!(w, b); w)
push!(CASES, (reversed_unassigned, (0,)), (reversed_unassigned, (1,)), (reversed_unassigned, (2,)),
      (reversed_unassigned, (3,)), (reversed_unassigned!, (0,)), (reversed_unassigned!, (2,)),
      (reversed_unassigned!, (3,)), (typed_literal, (4, -9)))

sliced(v::Vector{Int64}, a::Int64, b::Int64) = (w = v[a:b]; push!(w, 99); (w, v))
tail_(v::Vector{Int64}, a::Int64) = v[a:end]
sliced_big(v::Vector{BigInt}, a::Int64, b::Int64) = v[a:b]
function slice_length_or(v::Vector{Int64}, a::Int64, b::Int64)
    try
        return length(v[a:b])
    catch
        return -1
    end
end
for v in (Int64[], Int64[10, 20, 30]), (a, b) in ((1, 0), (1, 1), (2, 3), (0, 1), (3, 4),
        (typemax(Int64), typemin(Int64)), (typemin(Int64), typemax(Int64)))
    push!(CASES, (slice_length_or, (v, a, b)))
end
function slice_after_throw(v::Vector{Int64}, a::Int64, b::Int64)
    try
        throw(7)
    catch
        try
            return length(v[a:b])
        catch current
            return current isa Int64 ? current : -1
        end
    end
end
push!(CASES, (slice_after_throw, (Int64[8], 0, 1)), (slice_after_throw, (Int64[8], 1, 1)))
function slice_rows!(rows::Vector{Vector{Int64}}, a::Int64, b::Int64)
    part = rows[a:b]
    push!(part[1], 42)
    return (part, rows)
end
let row = Int64[1]
    push!(CASES, (slice_rows!, ([row, row, [3]], 2, 3)))
end
for v in VS, a in Int64[-1, 0, 1, 2, 3, 4, 7], b in Int64[-2, 0, 1, 2, 3, 4, 8]
    push!(CASES, (sliced, (v, a, b)))
end
for v in VS, a in Int64[-1, 0, 1, 2, 3, 4, 5, 9]
    push!(CASES, (tail_, (v, a)))
end
push!(CASES, (sliced_big, (BigInt[1, big(10)^30, -5], 2, 3)), (sliced_big, (BigInt[1], 1, 2)),
      (sliced, (Int64[1, 2, 3], typemin(Int64), typemax(Int64))), (sliced, (Int64[1, 2, 3], typemax(Int64), typemin(Int64))),
      (sliced, (Int64[1, 2, 3], 2, typemax(Int64))), (sliced, (Int64[1, 2, 3], typemin(Int64), 2)))

reverse_argument!(v::Vector{BigInt}) = reverse!(v)
function catch_partial_reverse!(v::Vector{BigInt})
    try
        reverse!(v)
    catch
        return v
    end
    return v
end

function append_then_divide!(v::Vector{Int64}, d::Int64)
    push!(v, d)
    return div(10, d)
end

let v = Vector{BigInt}(undef, 4)
    v[1], v[2], v[4] = big(1), big(2), big(4)
    push!(CASES, (reverse_argument!, (v,)), (catch_partial_reverse!, (v,)))
end
push!(CASES, (reverse_argument!, (Vector{BigInt}(undef, 1),)),
      (append_then_divide!, (Int64[5], 0)), (append_then_divide!, (Int64[5], 2)))

sort_alias!(v::Vector{T}) where T = (sort!(v), v)
for T in (Int8, UInt8, Int16, UInt16, Int32, UInt32, Int64, UInt64, Int128, UInt128)
    for xs in (T[], T[one(T)], T[typemax(T), typemin(T), one(T), typemax(T), zero(T)],
               T[mod(71i, 29) for i in 1:96])
        push!(CASES, (sort_alias!, (xs,)))
    end
end
