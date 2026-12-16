# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

struct Rejected
    code::Int64
end

function classify(x::Float64)
    @ensures result == 1
    try
        log(x)
        throw(Rejected(1))
    catch e
        return e isa Rejected ? e.code : 0
    end
end
