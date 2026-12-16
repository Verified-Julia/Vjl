# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function get_or(v::Vector{Int64}, i::Int64)
    @ensures result == ((1 <= i && i <= length(v)) ? v[i] : -1)
    try
        return @inbounds v[i]
    catch
        return -1
    end
end
