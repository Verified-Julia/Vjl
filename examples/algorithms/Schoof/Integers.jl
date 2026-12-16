# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

@library function Base.invmod(a::BigInt, m::BigInt)::BigInt
    @requires m >= 2 && any(r -> mod(a * r, m) == 1, 0:m-1)
    @ensures 0 <= result < m && mod(a * result, m) == 1
end
