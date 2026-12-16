# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function pack_one(x::UInt64)
    words = UInt64[]
    push!(words, x)
    return (words, length(words))
end

function read_after_write(x::UInt64, y::UInt64)
    @ensures result[1] == x && result[2] == y
    pair = pack_one(x)
    words, n = pair
    before = words[n]
    words[n] = y
    return (before, pair[1][n])
end

function nested_words(x::UInt64)
    words = UInt64[]
    push!(words, x)
    return (x, (words, words))
end

function read_nested(x::UInt64)
    @ensures result[1] == x && result[2] == x
    _, pair = nested_words(x)
    return (pair[1][1], pair[2][1])
end
