# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function outer_after_inner(v::Vector{Int64}, i::Int64, b::Int64)
    @ensures result == (1 <= i <= length(v) ? 0 : (b == 0 ? 3 : 1))
    try
        try
            v[i]
            return 0
        catch
            try
                div(1, b)
            catch
            end
            rethrow()
        end
    catch e
        e isa DivideError && return 3
        return e isa BoundsError ? 1 : 2
    end
end
