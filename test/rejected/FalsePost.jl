# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function double(n::Int64)
    @requires 0 <= n < 2^62
    @ensures result == 2n + 1
    s = 0
    for i in 1:n
        @invariant s == 2 * (i - 1)
        @decreases n - i
        s += 2
    end
    return s
end
