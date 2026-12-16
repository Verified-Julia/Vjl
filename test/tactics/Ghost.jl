# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function advance(i::Int64, n::Int64)
    while i < n
        i += 1
    end
    return i
end

function useadvance(n::Int64)
    @requires 0 <= n <= 100
    @ensures result == n
    return advance(0, n)
end
