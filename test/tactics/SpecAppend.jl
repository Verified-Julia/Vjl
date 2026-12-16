# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

@spec function extends(x::Vector{Int64}, n::Int64)
    @decreases n - length(x)
    return length(x) >= n ? true : any(a -> extends([x; [a]], n), 0:1)
end

function f(n::Int64)
    @requires 0 <= n <= 3
    @ensures extends(Int64[], n)
    return 0
end
