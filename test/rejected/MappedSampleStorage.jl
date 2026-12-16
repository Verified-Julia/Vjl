# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function record_sample_size!(sizes::Vector{Int64}, samples::Vector{Float64})
    @modifies sizes
    @requires length(sizes) < typemax(Int64)
    @ensures sizes == [old(sizes); length(samples)]
    push!(sizes, length(samples))
    return nothing
end
