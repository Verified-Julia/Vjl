# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

"""
    first_index(v, x)

The first position of `x` in `v`, or 0 when `v` does not contain `x`.
"""
function first_index(v::Vector{Int64}, x::Int64)
    @ensures (result == 0 && !any(k -> v[k] == x, 1:length(v))) ||
             (1 <= result <= length(v) && v[result] == x && all(k -> v[k] != x, 1:result-1))
    for i in 1:length(v)
        @invariant all(k -> v[k] != x, 1:i-1)
        @decreases length(v) - i
        if v[i] == x
            return i
        end
    end
    return 0
end

"""
    count_below(v, bound)

How many elements of `v` are smaller than `bound`.
"""
function count_below(v::Vector{Int64}, bound::Int64)
    @ensures result == below(v, bound, length(v))
    c = 0
    for i in 1:length(v)
        @invariant 0 <= c <= i - 1 && c == below(v, bound, i - 1)
        @decreases length(v) - i
        if v[i] < bound
            c += 1
        end
    end
    return c
end
