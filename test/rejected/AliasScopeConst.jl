# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function shift_copy!(v::Vector{Int64})
    @modifies v
    @requires length(v) == 64
    @ensures v[3] == v[1]
    Base.Experimental.@aliasscope begin
        s = Base.Experimental.Const(v)
        @inbounds for i in 1:63
            v[i + 1] = s[i]
        end
    end
    return nothing
end
