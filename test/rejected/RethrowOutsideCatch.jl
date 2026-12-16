# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function rethrow_outside(k::Int64)
    @ensures result != 2
    try
        rethrow(KeyError(k))
    catch e
        e isa KeyError && return 1
        e isa ErrorException && return 2
        return 0
    end
end
