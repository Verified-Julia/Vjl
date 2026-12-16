# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function nonpositive_two(x::Int64)
    if x <= 0
        @requires x == 0
        @ensures result == 2
        return 2
    end
    return 2
end
