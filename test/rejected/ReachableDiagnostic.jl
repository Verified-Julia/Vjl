# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function checked_dimension(n::Int64)
    @ensures result == n
    n > 63 && throw(ArgumentError("dimension $n exceeds the limit for $UInt64"))
    return n
end
