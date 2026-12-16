# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function twice(x::Int64)
    @requires 0 <= x < 2^40
    @ensures result == 2x && undefined_name(x)
    return x + x
end
