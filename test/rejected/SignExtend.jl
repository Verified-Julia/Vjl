# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

using Core.Intrinsics: sext_int
function widen8(x::UInt8)
    @requires x == 255
    @ensures result == 255
    return sext_int(Int64, x)
end
