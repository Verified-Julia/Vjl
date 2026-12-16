# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

remove_last!(v::Vector{Int64}) = pop!(v)

function shrink_with_matrix!(a::Matrix{Int64}, v::Vector{Int64})
    @requires size(a, 1) == 2 && size(a, 2) == 2 && length(v) == 4
    @modifies v
    @ensures result == old(a)[2, 2]
    remove_last!(v)
    return a[2, 2]
end
