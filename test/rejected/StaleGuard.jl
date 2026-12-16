# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function stale_guard(x::Int64)
    @requires 0 <= x <= 100
    @ensures result <= 100
    x > 50 && return 0
    i = 0
    while i < 100
        @invariant 0 <= i < 100
        @decreases 100 - i
        x = x + 1
        i += 1
    end
    return x
end
