# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function stale(i::Int64)
    @ensures result == 2
    r = 0
    e = 0
    try
        throw(1)
    catch e
        if e isa Int64
            r += 1
        end
    end
    try
        i == 0 ? throw(2) : error("boom")
    catch e
        if e isa Int64
            r += 1
        end
    end
    return r
end
