# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function increment(x::Int64)
    @requires x < 100
    @ensures result == x + 1
    x = x + 1
    return x
end
