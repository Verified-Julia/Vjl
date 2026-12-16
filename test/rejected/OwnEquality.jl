# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

struct R
    x::Int64
end
Base.:(==)(a::R, b::R) = false
function f(a::R)
    @ensures result == (a == a)
    return true
end
