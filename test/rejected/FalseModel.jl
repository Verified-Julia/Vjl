# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

@spec double(x::Int64) = 2 * x

function triple(x::Int64)
    @requires 0 <= x <= 1000
    @ensures result == double(x)
    return 3 * x
end
