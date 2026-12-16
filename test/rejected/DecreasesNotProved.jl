# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

@spec function climb(n::Int64)
    @decreases n
    return n <= 0 ? 0 : climb(n + 1)
end

function start(n::Int64)
    @ensures result == climb(n)
    return climb(n)
end
