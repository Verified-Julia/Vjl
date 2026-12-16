# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

struct Reading
    sensor::Int64
    value::Float64
end

mutable struct Accumulator
    count::Int64
    window::Tuple{Int64,Int64}
    latest::Reading
    Accumulator(count::Int64) = new(count)
end

function sensor_table(n::Int64)
    @requires 0 <= n <= 1000
    @ensures length(result) == n && all(k -> result[k].sensor == k, 1:n)
    v = Vector{Reading}(undef, n)
    i = 1
    while i <= n
        v[i] = Reading(i, 0.5)
        i += 1
    end
    return v
end

function pair_table(n::Int64)
    @requires 0 <= n <= 1000
    @ensures length(result) == n && all(k -> result[k][1] == k && result[k][2] == 2 * k, 1:n)
    v = Vector{Tuple{Int64,Int64}}(undef, n)
    i = 1
    while i <= n
        v[i] = (i, 2 * i)
        i += 1
    end
    return v
end

function settled(n::Int64)
    @requires 0 <= n <= 1000
    @ensures result == 3 * n
    a = Accumulator(n)
    a.window = (n, 2 * n)
    a.latest = Reading(n, 1.0)
    return a.count + a.window[2]
end
