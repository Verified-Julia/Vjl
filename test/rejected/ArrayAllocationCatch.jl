# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function disputed_array_boundary(n::Int64)
    @requires n == typemax(Int64)-1
    @ensures result
    try
        Vector{Nothing}(undef, n)
        return false
    catch
        return true
    end
end
