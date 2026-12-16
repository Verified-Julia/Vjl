# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function power(b::BigInt, n::Int64)
    @requires n >= 0
    @ensures result == b^n
    acc = big(1)
    for i in 1:n
        @invariant acc == b^(i - 1)
        @decreases n - i
        acc *= b
    end
    return acc
end
