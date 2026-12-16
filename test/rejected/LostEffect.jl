# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function pusher(v::Vector{Int64})
    push!(v, 1)
    error("x")
end

function unchanged(v::Vector{Int64})
    @modifies v
    @ensures result == length(v) && v == old(v)
    try
        pusher(v)
    catch
    end
    return length(v)
end
