# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function karatsuba_nonnegative(x::BigInt, y::BigInt)
    @requires x >= 0 && y >= 0
    @ensures result == x * y
    @decreases x + y
    ten = big(10)
    if x < ten || y < ten
        return x * y
    end
    b = ten
    while b * b < x || b * b < y
        @invariant b >= 10 && (b * b < x || b * b < y) && x >= 10 && y >= 10
        @decreases x + y - b
        b = b * ten
    end
    @invariant b >= 10 && (b <= x || b <= y) && x >= 10 && y >= 10
    xh = div(x, b)
    xl = rem(x, b)
    yh = div(y, b)
    yl = rem(y, b)
    z2 = karatsuba_nonnegative(xh, yh)
    z0 = karatsuba_nonnegative(xl, yl)
    z1 = (karatsuba_nonnegative(xh + xl, yh + yl) - z2) - z0
    return (z2 * (b * b) + z1 * b) + z0
end

function karatsuba(x::BigInt, y::BigInt)
    @ensures result == x * y
    zero = big(0)
    if x < zero
        if y < zero
            return karatsuba_nonnegative(zero - x, zero - y)
        else
            return zero - karatsuba_nonnegative(zero - x, y)
        end
    else
        if y < zero
            return zero - karatsuba_nonnegative(x, zero - y)
        else
            return karatsuba_nonnegative(x, y)
        end
    end
end
