# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function test(b::Bool)
    @ensures result == true
    x = b ? Int64[] : UInt64[]
    return x isa Vector{Int64}
end
