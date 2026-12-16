# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function double(n::Int64)
    @requires n >= 0
    @ensures result == big(2) * n
    return n + n
end
