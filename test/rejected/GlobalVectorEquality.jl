# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

buf::Vector{Int64} = [1, 2, 3]

function renew()
    @ensures buf != old(buf)
    global buf = copy(buf)
    return nothing
end
