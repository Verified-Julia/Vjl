# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function missing_key(key::Int16)
    @ensures result == 0
    d = Dict{Int16,Int32}()
    return d[key]
end
