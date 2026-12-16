# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function magnitude(x::Float64)
    @ensures !(result < 0.0)
    @ensures isequal(result, abs(x))
    return abs(x)
end

function restore_sign(x::Float64)
    @ensures isequal(result, x)
    opposite = -x
    return -opposite
end

function add_half_ulp(x::Float64)
    @requires isequal(x, 1.0)
    @ensures isequal(result, 1.0)
    return x + 0x1.0p-53
end

function safe_root(x::Float64)
    @ensures x < 0.0 || isequal(result, sqrt(x))
    @ensures !(x < 0.0) || isequal(result, 0.0)
    return x < 0.0 ? 0.0 : sqrt(x)
end
