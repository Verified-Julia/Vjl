# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function f(v::Vector{Int64}, length::Int64)
    @ensures result == length(v)
    return size(v)[1]
end
