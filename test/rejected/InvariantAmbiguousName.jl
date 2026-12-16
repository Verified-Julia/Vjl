# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function settle(n::Int64)
    @requires 0 <= n && n <= 100
    @ensures result == n
    s = 0
    let i = 1
        s += i - 1
    end
    let i = 2
        while s < n
            @invariant s <= n && i == 2
            s += 1
        end
    end
    return s
end
