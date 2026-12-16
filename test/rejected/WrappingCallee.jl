# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function inner_add(a::Int64, b::Int64)
    return a + b
end

function outer(a::Int64, b::Int64)
    @ensures result == a + b
    return inner_add(a, b)
end
