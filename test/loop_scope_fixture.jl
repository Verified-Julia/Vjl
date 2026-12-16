# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function count_twice(n::Int64)
    @requires 0 <= n && n <= 100
    @ensures result == 2 * n
    s = 0
    for i = 1:n
        @invariant s == i - 1
        s += 1
    end
    for i = 1:n
        s += 1
    end
    return s
end
