# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function same(a::BigInt, b::BigInt)
    @ensures result == true
    return a === a
end
