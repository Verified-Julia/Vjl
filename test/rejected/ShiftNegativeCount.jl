# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function shift_signed(x::UInt64, n::Int64)
    @requires x == 1 && -3 <= n <= 3
    @ensures result >= 1
    return x << n
end
