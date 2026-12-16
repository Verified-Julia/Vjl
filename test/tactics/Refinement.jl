# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function successor(n::BigInt)
    @requires 0 <= n
    @ensures n < result
    return n + 1
end

function bounds(n::BigInt)
    @requires 0 <= n
    @ensures result[1] < result[2]
    return (n, n + 1)
end
