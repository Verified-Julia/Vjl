# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function fixed_limit(x::T) where {T <: Unsigned}
    @ensures result == typemax(T)
    return UInt64(65535)
end

@instance fixed_limit(::UInt16)
@instance fixed_limit(::UInt64)
