# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function scrub!(v::Vector{Int64})
    @modifies v
    empty!(v)
    return nothing
end

function caller!(v::Vector{Int64})
    @modifies v
    @ensures true
    scrub!(v)
    return nothing
end
