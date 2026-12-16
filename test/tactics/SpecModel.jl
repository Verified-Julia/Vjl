# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

@spec function byte_total(d::Vector{UInt8}, n::Int64)
    @decreases n
    return n <= 0 ? 0 : byte_total(d, n - 1) + (n <= length(d) ? d[n] + 0 : 0)
end

@spec checksum(d::Vector{UInt8}) = mod(byte_total(d, length(d)), 251)

@spec ascii(d::Vector{UInt8}, n::Int64) = all(k -> d[k] < 128, 1:n)

function sum_bytes(d::Vector{UInt8})
    @requires length(d) <= 1000
    @ensures result == byte_total(d, length(d))
    s = 0
    i = 1
    while i <= length(d)
        s += d[i]
        i += 1
    end
    return s
end

function check(d::Vector{UInt8})
    @requires length(d) <= 1000
    @ensures result == checksum(d)
    return mod(sum_bytes(d), 251)
end

function first_ascii(d::Vector{UInt8})
    @requires 1 <= length(d)
    @ensures result ? ascii(d, 1) : !ascii(d, 1)
    return d[1] < 128
end

function first_total(d::Vector{UInt8})
    @requires 1 <= length(d) <= 1000
    @ensures result == byte_total(d[1:1], 1)
    return d[1] + 0
end
