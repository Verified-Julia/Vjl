# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function element(v::Vector{Int64}, i::Int64)
    @requires i >= 1
    @ensures result == v[i]
    return v[i]
end
