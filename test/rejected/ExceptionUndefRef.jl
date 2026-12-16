# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

mutable struct Holder
    x::Vector{Int64}
    Holder() = new()
end

function read_unset(n::Int64)
    @ensures result == 2
    h = Holder()
    try
        return length(h.x)
    catch e
        return e === UndefRefError() ? 1 : 2
    end
end
