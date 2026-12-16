# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function count_steps(n::Int64)
    i = 0
    while i < n
        i += 1
    end
    return i
end

function counted(n::Int64)
    @requires 0 <= n
    @ensures result == n
    return count_steps(n)
end

function fixed_point(x::Int64)
    @requires x == 43
    @ensures result == 43
    return x
end
