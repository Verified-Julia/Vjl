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

function clear_upto!(buf::Vector{Int64}, n::Int64)
    @modifies buf
    @requires 0 <= n <= 1000 && length(buf) <= 1000
    @ensures length(buf) == length(old(buf))
    lim = length(buf)
    i = 1
    while i <= n
        @invariant 1 <= i <= n + 1 && length(buf) == length(old(buf))
        @decreases n + 1 - i
        if i <= lim
            buf[i] = 0
        end
        i += 1
    end
    return nothing
end

function bump_first!(sorted::Vector{Int64})
    @modifies sorted
    @requires 1 <= length(sorted) <= 100 && all(k -> 0 <= sorted[k] <= 100, 1:length(sorted))
    @ensures length(sorted) == length(old(sorted))
    count = zeros(Int64, length(sorted))
    i = 1
    while i <= length(sorted)
        @invariant 1 <= i <= length(sorted) && length(count) == length(sorted)
        @decreases length(sorted) + 1 - i
        count[i] = sorted[i] + 1
        i += 1
    end
    sorted[1] = count[1]
    return nothing
end

function grid_sum(n::Int64, w::Int64)
    @requires 0 <= n <= 100 && 0 <= w <= 1000
    @ensures 0 <= result <= 100 * 51 * 50
    w > 50 && return 0
    step = w + 1
    total = 0
    i = 0
    while i < n
        @invariant 0 <= i < n && 0 <= total <= i * 51 * 50
        @decreases (n - i, 1)
        j = 0
        while j < step
            @invariant 0 <= j < step && 0 <= total <= i * 51 * 50 + j * 50
            @decreases (n - i, 0, step - j)
            total += w
            j += 1
        end
        i += 1
    end
    return total
end

function clamp_small(x::Int64)
    @ensures 0 <= result <= 100
    x < 0 && return 0
    x > 100 && return 100
    return x
end

function sum_clamped(n::Int64, x::Int64)
    @requires 0 <= n <= 1000
    @ensures result >= 0
    c = clamp_small(x)
    acc = 0
    i = 0
    while i < n
        @invariant 0 <= i <= n && 0 <= acc <= i * 100
        @decreases n - i
        acc += c
        i += 1
    end
    return acc
end

function split_pair(n::Int64)
    @requires 0 <= n <= 100
    @ensures result[1] == n && result[2] == n + 1
    return (n, n + 1)
end

function sum_pair(n::Int64)
    @requires 0 <= n <= 100
    @ensures result >= 0
    a, b = split_pair(n)
    acc = 0
    i = 0
    while i < 10
        @invariant 0 <= i <= 10 && 0 <= acc <= i * 101
        @decreases 10 - i
        acc += b
        i += 1
    end
    return acc + a
end

function next_pair(n::Int64)
    return (n, n > 5, n + 1)
end

function sum_next(n::Int64)
    @requires 0 <= n <= 100
    @ensures result >= 0
    a, big, b = next_pair(n)
    acc = 0
    i = 0
    while i < 10
        @invariant 0 <= i <= 10 && 0 <= acc <= i * 101
        @decreases 10 - i
        if big
            acc += b
        end
        i += 1
    end
    return acc + a
end
