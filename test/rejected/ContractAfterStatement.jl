# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function late_guard(x::Int64)
    y = x + 1
    @requires y == 1
    @ensures result == y
    return y
end
