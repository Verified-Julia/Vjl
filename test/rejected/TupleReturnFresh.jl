# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function with_length(words::Vector{UInt64})
    return (words, length(words))
end

function count_words(words::Vector{UInt64})
    @ensures result == length(words)
    return with_length(words)[2]
end
