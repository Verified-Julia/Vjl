# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function recorded_sample_sizes(sizes::Vector{Int64}, samples::Vector{Float64})
    @requires length(sizes) < div(typemax(Int64) - 2, 8)
    @ensures result == [sizes; length(samples)]
    return [sizes; length(samples)]
end

struct SampleLabel{T}
    id::Int64
end

function distinct_label_vectors(a::Vector{SampleLabel{Int64}}, b::Vector{SampleLabel{UInt64}})
    @ensures !result
    return a === b
end

function distinct_nested_vectors(a::Vector{Vector{Vector{Int64}}}, b::Vector{Vector{Vector{UInt64}}})
    @ensures !result
    return a === b
end

function read_after_copy_update(a::Vector{Int64}, b::Vector{Int64}, x::Int64)
    @requires !isempty(a) && !isempty(b)
    @ensures result[1] == x && result[2] == b[1]
    work = copy(a)
    work[1] = x
    return (work[1], b[1])
end
