# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

mutable struct Partial
    id::Int64
    window::Tuple{Int64,Int64}
    Partial(id::Int64) = new(id)
end

function unwritten_window(id::Int64)
    @ensures result == 0
    p = Partial(id)
    return p.window[1]
end
