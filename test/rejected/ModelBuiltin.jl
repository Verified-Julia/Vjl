# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

@model Int64 Int8

function ident(x::Int64)
    @ensures result < 200
    return x
end
