# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

matrix_elements(a::Matrix{Int64}) = vec(a)

@library function matrix_elements(a::Matrix{Int64})::Vector{Int64}
    @ensures length(result) == length(a)
end

function grow_library_view(x::Int64)
    @ensures result == 0
    a = fill(x, 2, 2)
    v = matrix_elements(a)
    push!(v, 9)
    v[1] = 0
    return a[1, 1]
end
