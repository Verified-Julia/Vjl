# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

n::Int64 = 0
readn() = n
function same(n::Int64)
    @ensures result == n
    return readn()
end
