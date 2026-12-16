# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

module Inner

using VJLContracts

function sumto(n::Int64)
    @requires 0 <= n <= 100
    @ensures result == n
    s = 0
    i = 0
    while i < n
        @invariant 0 <= i < n && s == i
        @decreases n - i
        i += 1
        s += 1
    end
    return s
end

end
