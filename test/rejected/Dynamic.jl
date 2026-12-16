# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function total(v::Vector{Any})
    @ensures true
    s = 0
    for x in v
        s += x
    end
    return s
end
