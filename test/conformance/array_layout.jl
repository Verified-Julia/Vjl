# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

layout_zeros(n::Int64) = length(zeros(UInt64, n))
layout_junk(n::Int64) = length(Vector{UInt16}(undef, n))
layout_refs(n::Int64) = length(Vector{String}(undef, n))
layout_tuple(n::Int64) = length(fill((UInt8(1), UInt64(2)), n))

function layout_caught(n::Int64)
    try
        return length(fill(big(42), n))
    catch
        return Int64(-1)
    end
end

function layout_singleton(n::Int64)
    v = Vector{Nothing}(undef, n)
    return n == 0 ? nothing : v[n]
end

layout_concat(a::Vector{Int64}, b::Vector{Int64}) = vcat(a, b)
layout_scalar(a::Vector{Int64}, x::Int64) = vcat(a, x)
layout_bytes(v::Vector{UInt8}, a::Int64, b::Int64) = (copy(v), reverse(v), v[a:b])

function layout_tuple_refs(write_first::Bool)
    v = Vector{Tuple{Int64,String}}(undef, 1)
    if write_first
        v[1] = (42, "set")
    end
    try
        return v[1][1]
    catch
        return Int64(-1)
    end
end

struct LayoutSample
    tick::Int8
    level::Float64
end

function layout_inline(n::Int64)
    v = Vector{Tuple{UInt8,Int64}}(undef, n)
    w = Vector{LayoutSample}(undef, n)
    for i in 1:n
        v[i] = (UInt8(i), -i)
        w[i] = LayoutSample(Int8(i), 0.5)
    end
    return (v, w)
end

function layout_matrix(n::Int64)
    try
        return length(fill(UInt64(1), n, 2))
    catch
        return Int64(-1)
    end
end

const CASES = Any[]
for (f, width) in ((layout_zeros, 8), (layout_junk, 2), (layout_refs, 8), (layout_tuple, 16), (layout_caught, 8))
    for n in (-1, 0, 3, div(typemax(Int64), width)+1)
        push!(CASES, (f, (n,)))
    end
end
for n in (-1, 0, 3, typemax(Int64))
    push!(CASES, (layout_singleton, (n,)))
end
push!(CASES, (layout_concat, (Int64[1, 2], Int64[3])), (layout_scalar, (Int64[1], Int64(2))),
      (layout_bytes, (UInt8[4, 5], 2, 2)), (layout_bytes, (UInt8[4], -5, -6)),
      (layout_bytes, (UInt8[4], 0, 1)))
push!(CASES, (layout_inline, (0,)), (layout_inline, (3,)), (layout_inline, (-1,)),
      (layout_inline, (div(typemax(Int64), 16)+1,)))
push!(CASES, (layout_tuple_refs, (true,)), (layout_tuple_refs, (false,)),
      (layout_matrix, (3,)), (layout_matrix, (-1,)), (layout_matrix, (div(typemax(Int64), 16)+1,)))
