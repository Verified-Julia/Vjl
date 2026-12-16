# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function half(n::Int64)
    @ensures result == n ÷ 2
    return n ÷ 2
end

error("this program fails while it is loaded")
