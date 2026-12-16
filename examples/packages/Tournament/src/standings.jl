# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

"""
    rank_of(scores, s)

The rank of the first team with score `s` in a table of scores sorted by rank, or 0.
"""
function rank_of(scores::Vector{Int64}, s::Int64)
    @ensures result == 0 || (1 <= result <= length(scores) && scores[result] == s)
    return first_index(scores, s)
end

"""
    total_games(teams)

The number of games when every group of `teams[k]` teams plays a round robin.
"""
function total_games(teams::Vector{Int64})
    @requires all(k -> 1 <= teams[k] <= 2^20, 1:length(teams)) && length(teams) <= 2^20
    @ensures result >= 0
    t = 0
    for k in 1:length(teams)
        @invariant 0 <= t <= (k - 1) * 2^40
        @decreases length(teams) - k
        t += games(teams[k])
    end
    return t
end
