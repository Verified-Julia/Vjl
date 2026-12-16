# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function same(x::Int64, y::Int64)
    @requires x == 1 && y == 2
    @ensures begin x = y; x == y end && x == 1
    return x
end
