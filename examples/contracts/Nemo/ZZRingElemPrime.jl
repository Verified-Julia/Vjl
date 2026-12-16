# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

@spec zz_prime(n::BigInt) = n >= 2 && all(d -> mod(n, d) != 0, 2:n-1)

@library function Nemo.next_prime(x::ZZRingElem)::ZZRingElem
    @ensures result > x && zz_prime(result) && all(q -> !zz_prime(q), x+1:result-1)
end
