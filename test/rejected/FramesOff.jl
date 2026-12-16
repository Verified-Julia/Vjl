# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function room_sum(n::Int64, room::Int64)
    @requires 0 <= n <= 1000
    @ensures result >= 0
    room >= 32768 && return 0
    room < 0 && return 0
    acc = 0
    i = 0
    while i < n
        @invariant 0 <= i <= n && 0 <= acc <= i * 32767
        @decreases n - i
        acc += room
        i += 1
    end
    return acc
end

