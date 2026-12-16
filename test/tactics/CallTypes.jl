# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function clear_first!(words::Vector{UInt64})
    @requires !isempty(words)
    @modifies words
    @ensures length(words) == length(old(words))
    words[1] = UInt64(0)
    return nothing
end

function refresh_words!(words::Vector{UInt64})
    @requires !isempty(words)
    @modifies words
    @ensures all(word -> word <= typemax(UInt64), words)
    clear_first!(words)
    return nothing
end
