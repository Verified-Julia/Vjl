# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function first_of(a::Vector{Int64}, b::Vector{Int64})
    @modifies a
    @requires !isempty(a) && !isempty(b)
    @ensures result == b[1]
    x = b[1]
    a[1] = 0
    return b[1] - (b[1] - x)
end
