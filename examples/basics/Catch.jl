# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

positive(n::Int64) = n > 0 ? n : throw(ArgumentError("not positive"))

function or_one(n::Int64)
    @ensures n > 0 ? (result == n || result == 1) : result == 1
    try
        return positive(n)
    catch
        return 1
    end
end

function count_positive(v::Vector{Int64})
    @ensures 0 <= result <= length(v)
    count = 0
    for i in 1:length(v)
        @invariant 0 <= count < i
        @decreases length(v) - i
        try
            positive(v[i])
            count += 1
        catch
        end
    end
    return count
end

function get_or(v::Vector{Int64}, i::Int64, default::Int64)
    @ensures result == (1 <= i <= length(v) ? v[i] : default)
    try
        return v[i]
    catch
        return default
    end
end
