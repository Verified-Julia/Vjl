# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

struct GrowthKey end

function Base.getindex(v::Vector{Int64}, ::GrowthKey)
    append!(v, Int64[10, 20, 30, 40])
    return length(v)
end

function grow_after_dispatch(use_integer::Bool)
    @ensures result == (use_integer ? [3, 3] : [3, 10, 20, 30, 40, 5])
    v = Int64[]
    push!(v, 3)
    key = use_integer ? 1 : GrowthKey()
    value = v[key]
    push!(v, value)
    return v
end
