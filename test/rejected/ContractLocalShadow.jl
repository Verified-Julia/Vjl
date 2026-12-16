# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

const LIMIT = 10

function clampit(x::Int64)
    @ensures result == LIMIT
    LIMIT = x
    return 10
end
