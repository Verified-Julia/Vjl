# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

pick(t::Tuple{Int64,Int64}) = 1
pick(t::Tuple{Bool,Bool}) = 2
function choose(b::Bool)
    @ensures result == 2
    x = b ? (1, 2) : (true, false)
    return pick(x)
end
