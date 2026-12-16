# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function zero(n::Int64)
    @ensures result == div(n, n) - 1
    return 0
end
