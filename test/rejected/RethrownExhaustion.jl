# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function swallowed(v::Vector{Int64})
    @modifies v
    @requires length(v) < 1000
    @ensures result == 1
    try
        try
            push!(v, 1)
        finally
            push!(v, 2)
        end
        return 1
    catch
        return 0
    end
end
