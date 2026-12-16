# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function missing_as_bounds(key::UInt8)
    @ensures result == 1
    d = Dict{UInt8,Int64}()
    try
        d[key]
        return 1
    catch e
        return e isa BoundsError ? 1 : 0
    end
end
