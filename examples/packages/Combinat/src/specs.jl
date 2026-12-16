# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

"""
    fact_spec(n)

`n!` for `n ≥ 0`, and 1 for negative `n`: the factorial that contracts mention.
"""
@spec function fact_spec(n::BigInt)
    @decreases n
    return n <= 0 ? big(1) : n * fact_spec(n - 1)
end

"""
    below(v, bound, n)

How many of the first `n` elements of `v` are smaller than `bound`.
"""
@spec below(v::Vector{Int64}, bound::Int64, n::Int64) = count(k -> v[k] < bound, 1:n)
