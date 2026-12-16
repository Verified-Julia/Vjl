# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

struct Wide
    x::Int64
end

function narrow(p::Wide)
    @ensures result == Int64(UInt8(p.x))
    return p.x
end
