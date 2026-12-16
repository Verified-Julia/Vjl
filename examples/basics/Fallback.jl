# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function first_or(v::Vector{Int64}, default::Int64)
    @ensures result == (isempty(v) ? default : v[1])
    try
        w = copy(v)
        return w[1]
    catch
        return isempty(v) ? default : v[1]
    end
end
