# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function checked_slice(v::Vector{Int64})
    @ensures result >= 0
    try
        return length(v[0:1])
    catch
        return -1
    end
end
