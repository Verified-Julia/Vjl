# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

struct MyErr
    code::Int64
end

function lookup(v::Vector{Int64}, i::Int64)
    @ensures i == 0 ? (result == 7 || result == -1) : (1 <= i <= length(v) ? result == v[i] : result == -1)
    try
        i == 0 && throw(MyErr(7))
        return v[i]
    catch e
        e isa MyErr && return e.code
        return -1
    end
end
