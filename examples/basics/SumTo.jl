# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function sumto(n::Int64)
    @requires 0 <= n < 2^31
    @ensures result == n * (n + 1) ÷ 2
    s = 0
    for i in 1:n
        @invariant s == (i - 1) * i ÷ 2
        @decreases n - i
        s += i
    end
    return s
end
