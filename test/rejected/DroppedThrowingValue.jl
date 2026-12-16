# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function boom(x::Float64)
    @ensures result == true
    try
        throw((log(x); 1))
    catch e
        return e isa Int64
    end
end
