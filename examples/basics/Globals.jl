# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

calls::Int64 = 0

function record(n::Int64)
    @requires 0 <= calls < 1000 && 0 <= n < 1000
    @ensures calls == old(calls) + 1 && result == n + old(calls)
    global calls
    seen = calls
    calls = seen + 1
    return n + seen
end

function peek()
    @ensures result == calls && calls == old(calls)
    return calls
end
