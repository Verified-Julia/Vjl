# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

"""
    games(teams)

The number of games in a single round robin between `teams` teams.
"""
function games(teams::Int64)
    @requires 1 <= teams <= 2^30
    @ensures result == teams * (teams - 1) ÷ 2
    return triangular(teams - 1)
end

"""
    middle_seat(first, last)

The seat halfway along a row of seats numbered `first:last`.
"""
function middle_seat(first::Int32, last::Int32)
    @requires first <= last && last - first <= typemax(Int32)
    @ensures first <= result <= last
    return midpoint(first, last)
end
