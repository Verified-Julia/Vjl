# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function identity_word(x::T) where {T <: Unsigned}
    @ensures result == x
    return x
end

@instance identity_word(::UInt16)

identity_word(x::UInt16) = zero(x)
