# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

struct Stack
    items::Vector{Int64}
    limit::Int64
end

function clear_first(s::Stack)
    @requires 1 <= length(s.items)
    @ensures result == 0
    s.items[1] = 0
    return 0
end
