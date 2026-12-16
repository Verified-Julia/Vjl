# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function second(t::Tuple{Bool,Vector{Int64}})
    @ensures result == length(t[2]) + 1
    return length(t[2])
end
