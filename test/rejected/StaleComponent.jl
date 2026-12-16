# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function next_of(n::Int64)
    return (n, n + 1)
end

function stale_component(n::Int64)
    @requires 0 <= n <= 100
    @ensures result <= 101
    a, b = next_of(n)
    i = 0
    while i < 10
        @invariant 0 <= i <= 10
        @decreases 10 - i
        b = b + a
        i += 1
    end
    return b - a
end
