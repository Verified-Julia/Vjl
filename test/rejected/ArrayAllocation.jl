# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function unrestricted_allocation(n::Int64)
    @requires n >= 0
    @ensures result == n
    return length(zeros(UInt64, n))
end
