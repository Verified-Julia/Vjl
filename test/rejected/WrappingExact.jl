# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function wadd(a::Int64, b::Int64)
    @ensures result == a + b
    return a + b
end
