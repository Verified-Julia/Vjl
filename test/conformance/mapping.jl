# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

plus_one(x::Int64) = x + 1
increment_all(v::Vector{Int64}) = map(plus_one, v)
shift_all(v::Vector{Int64}, delta::Int64) = map(x -> x - delta, v)
signs(v::Vector{Int64}) = map(x -> x < 0, v)
rounded(v::Vector{Float64}) = map(sqrt, v)
quotients(v::Vector{Int64}) = map(x -> div(24, x), v)
function counted_quotients!(counts::Vector{Int64}, v::Vector{Int64})
    return map(v) do x
        push!(counts, x)
        div(24, x)
    end
end

const CASES = Any[]
for v in (Int64[], [0], [1, -2, 4], [typemin(Int64), typemax(Int64)], [8, 0, -6])
    push!(CASES, (increment_all, (v,)), (shift_all, (v, 3)), (signs, (v,)),
          (quotients, (v,)), (counted_quotients!, (Int64[], v)))
end
for v in (Float64[], [0.0, -0.0, 4.0, Inf, NaN], [4.0, -1.0, 1.0])
    push!(CASES, (rounded, (v,)))
end
