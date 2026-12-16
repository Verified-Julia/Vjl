# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function tally(n::Int64)
    @requires 0 <= n <= 1000
    @ensures result == n + 1
    total = 0
    add = x -> (total += x)
    add(n)
    add(1)
    return total::Int64
end
