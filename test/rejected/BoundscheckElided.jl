# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

@inline function checked_flag(i::Int64)
    r = 0
    @boundscheck r = 1
    return r
end

function flag(i::Int64)
    @ensures result == 1
    return @inbounds checked_flag(i)
end
