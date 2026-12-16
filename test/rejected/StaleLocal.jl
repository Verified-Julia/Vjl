# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function stale_local(n::Int64)
    @requires 0 <= n <= 100
    @ensures result <= 100
    x = n
    i = 0
    while i < 10
        @invariant 0 <= i < 10
        @decreases 10 - i
        x = x + 1
        i += 1
    end
    return x
end
