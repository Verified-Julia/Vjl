# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function shift_past_width(x::Int8, n::UInt64)
    @requires x == 1 && n == 257
    @ensures result == 0
    return x << n
end
