# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

global var"#exception"::Matrix{Int64} = fill(Int64(0), 1, 1)

function shrink_with_global_matrix!(v::Vector{Int64})
    @requires length(v) > 0
    @modifies v
    @ensures true
    pop!(v)
    return var"#exception"[1, 1]
end
