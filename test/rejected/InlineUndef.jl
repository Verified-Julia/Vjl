# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function caught_inline_bits(n::Int64)
    @requires n == 1
    @ensures result
    try
        v = Vector{Tuple{UInt8,UInt64}}(undef, n)
        v[n]
        return false
    catch
        return true
    end
end
