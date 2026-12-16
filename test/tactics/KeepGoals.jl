# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function tri(n::Int64)
    @requires 0 <= n <= 1000
    @ensures result >= 0
    s = 0
    i = 1
    while i <= n
        s += i
        i += 1
    end
    return s
end
