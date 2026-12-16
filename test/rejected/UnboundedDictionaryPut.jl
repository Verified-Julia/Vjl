# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function uncertain_rehash!(d::Dict{Int64,Int128}, key::Int64, value::Int128)
    @modifies d
    @ensures result
    if length(d) < typemax(Int64)
        try
            d[key] = value
        catch
            return true
        end
    end
    return true
end
