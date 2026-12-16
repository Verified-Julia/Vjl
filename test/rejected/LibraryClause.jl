# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

identity_value(x::Int64) = x

@library function identity_value(x::Int64)::Int64
    if x < 0
        @requires x == 0
    end
    @ensures result == x
end

function read_value(x::Int64)
    @ensures result == x
    return identity_value(x)
end
