# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function quotient(a::Int64, b::Int64)
    @requires a >= 0 && b >= 0
    @ensures result * b <= a
    return div(a, b)
end
