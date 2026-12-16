# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function positive_at(v::Vector{Int64}, i::Int64)
    @requires v[i] > 0
    @ensures result > 0
    return v[i]
end
