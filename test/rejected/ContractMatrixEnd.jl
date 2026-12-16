# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function pick(v::Vector{Int64}, m::Matrix{Int64})
    @requires length(v) == 3 && size(m, 1) == 5 && size(m, 2) == 1 && m[3, 1] == 3
    @ensures result == v[m[end, 1]]
    return v[3]
end
