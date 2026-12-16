# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

struct Box
    x::Any
end

struct Either
    x::Union{Vector{Int64},Vector{Int32},Int64,Nothing}
end

struct Pt
    a::Int64
    b::Int64
end

mutable struct Counter
    n::Int64
end

measure(x::Vector{Int64}) = length(x)
measure(x::Vector{Int32}) = 100 + length(x)
measure(x::Vector{UInt64}) = 200 + length(x)
measure(x::Vector{Bool}) = 300 + length(x)
measure(x::Vector{Vector{Int64}}) = 400 + length(x)
measure(x::Vector{Pt}) = 500 + length(x)
measure(x::Vector{Counter}) = 600 + length(x)
measure(x::Vector{String}) = 700 + length(x)
measure(x::Int64) = 1
measure(x::Int32) = 2
measure(x::Bool) = 3
measure(x::Nothing) = 4
measure(x::BigInt) = 5
measure(x::Float64) = 6
measure(x::String) = 7
measure(x::Tuple{Int64,Int64}) = 8
measure(x::Tuple{Int64,Vector{Int64}}) = 9 + length(x[2])
measure(x::Pt) = 10
measure(x::Counter) = 11 + x.n

open_box(b::Box) = measure(b.x)
open_either(e::Either) = measure(e.x)

wide(x::AbstractVector{<:Signed}) = 10
wide(x::Vector{Int64}) = 20
wide(x::Integer) = 30
wide(x::Tuple) = 40

wide_box(b::Box) = wide(b.x)

both(x::Vector{Int64}, y::Vector{Int64}) = 1
both(x::Vector{Int64}, y::Int64) = 2
both(x::Int64, y::Vector{Int64}) = 3
both(x::Int64, y::Int64) = 4

pair_boxes(a::Box, b::Box) = both(a.x, b.x)

kind_of(b::Box) = b.x isa Vector{Int64} ? 1 : b.x isa Vector{Int32} ? 2 : b.x isa Vector{Vector{Int64}} ? 3 : 0

function assert_vector(b::Box)
    try
        v = b.x::Vector{Int64}
        return length(v)
    catch
        return -1
    end
end

function total(bs::Vector{Box})
    s = 0
    for b in bs
        s += measure(b.x)::Int64
    end
    return s
end

function local_union(v::Vector{Int64}, w::Vector{Int32}, k::Int64)
    x = k == 0 ? v : k == 1 ? w : k == 2 ? (1, 2) : k == 3 ? "s" : k
    return measure(x)
end

const BOXED = Any[Int64[1, 2, 3], Int32[4], UInt64[], Bool[true, false], [Int64[1], Int64[]],
                  [Pt(1, 2)], [Counter(3), Counter(4)], ["a", "b", "c"], 5, Int32(6), true, nothing,
                  big(2)^70, 1.5, "text", (1, 2), (3, Int64[1, 2]), Pt(3, 4), Counter(9)]

const CASES = Any[]
for x in BOXED
    push!(CASES, (open_box, (Box(x),)), (kind_of, (Box(x),)), (assert_vector, (Box(x),)))
end
for x in (Int64[1, 2], Int32[3], Int64[], 7, Int8(3))
    push!(CASES, (wide_box, (Box(x),)))
end
for x in (Int64[1, 2], Int32[], 5, nothing)
    push!(CASES, (open_either, (Either(x),)))
end
for x in (Int64[1], 2), y in (Int64[3, 4], 5)
    push!(CASES, (pair_boxes, (Box(x), Box(y))))
end
push!(CASES, (total, (Box[Box(Int64[1, 2]), Box(3), Box("s"), Box(Int32[1, 2, 3])],)), (total, (Box[],)))
for k in -1:5
    push!(CASES, (local_union, (Int64[1, 2], Int32[3], k)))
end
