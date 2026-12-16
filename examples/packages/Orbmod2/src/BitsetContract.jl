# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

@spec orb_marked(seen::Vector{UInt64}, z::BigInt) = bit(seen[1 + div(z, 64)], mod(z, 64)) == 1

@spec orb_inserts(before::Vector{UInt64}, after::Vector{UInt64}, x::BigInt) =
    length(after) == length(before) &&
    all(z -> orb_marked(after, z) == (z == x || orb_marked(before, z)), big(0):64*big(length(after))-1)

@spec orb_complete(seen::Vector{UInt64}, n::Int64) =
    all(z -> orb_marked(seen, z) == (z < big(2)^n), big(0):64*big(length(seen))-1)

@instance _is_new_mod2!(::UInt64, ::Vector{UInt64}, ::Int64, ::UInt64)
@instance _find_next_after_mod2!(::UInt64, ::Vector{UInt64}, ::Int64, ::UInt64)
@instance _check_seen_mod2(::Vector{UInt64}, ::Int64, ::Int64)
