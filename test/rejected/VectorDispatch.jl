# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

kind(x::Vector{Int64}) = 1
kind(x::Vector{Int32}) = 2
function choose(b::Bool)
    @ensures result == 2
    x = b ? Int64[] : Int32[]
    return kind(x)
end
