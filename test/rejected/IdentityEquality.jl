# Copyright (c) 2026 Kamila Szewczyk
# SPDX-License-Identifier: AGPL-3.0-only

struct S
    x::BigInt
end
function f(a::Tuple{S}, b::Tuple{S})
    @requires a[1].x == b[1].x
    @ensures result == (a == b)
    return true
end
