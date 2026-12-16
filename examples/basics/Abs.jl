# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function absolute(x::Int64)
    @requires x != typemin(Int64)
    @ensures result >= 0 && (result == x || result == -x)
    if x < 0
        return -x
    end
    return x
end

function magnitude(x::Int64)
    @requires x != typemin(Int64)
    @ensures result == abs(old(x))
    if x < 0
        x = -x
    end
    return x
end
