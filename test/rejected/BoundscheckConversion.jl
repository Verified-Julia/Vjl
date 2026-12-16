# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

@inline function checked_byte(x::Int64)
    @boundscheck Int8(x)
    return x
end

function accepts_unchecked(x::Int64)
    @ensures result
    try
        @inbounds checked_byte(x)
        return true
    catch
        return false
    end
end
