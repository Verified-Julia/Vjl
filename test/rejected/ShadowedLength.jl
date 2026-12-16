# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

length(v::Vector{Int64}) = 42
function f(v::Vector{Int64})
    @ensures result == length(v)
    return lastindex(v)
end
