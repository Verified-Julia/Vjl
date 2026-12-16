# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function pisa2(a::Int64, b::Int64)
    @ensures result == 0
    try
        a == 7 && throw(1)
        return div(a, b)*0
    catch e
        return e isa DivideError ? 1 : 0
    end
end
