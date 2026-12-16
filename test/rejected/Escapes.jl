# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function must_be_positive(n::Int64)
    @ensures result == n
    n > 0 || throw(ArgumentError("not positive"))
    return n
end
