# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function first_of(a::Int64, rest::Int64...)
    @requires rest > 0
    @ensures result == a
    return a
end

@instance first_of(::Int64, ::Int64, ::Int64)
