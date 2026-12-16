# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function fill7!(from::Vector{Int64})
    from[1] = 7
    return nothing
end
@library function fill7!(from::Vector{Int64})::Nothing
    @requires length(from) >= 1
    @modifies from
    @ensures true
end
function f(v::Vector{Int64})
    @requires length(v) >= 1
    @ensures result == v[1]
    x = v[1]
    fill7!(v)
    return x
end
