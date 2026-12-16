# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function triangle(n::Int64)
    if n <= 0
        return 0
    end
    return n + triangle(n - 1)
end

function total(n::Int64)
    @requires 0 <= n <= 1000
    @ensures 2 * result == n * (n + 1)
    return triangle(n)
end
