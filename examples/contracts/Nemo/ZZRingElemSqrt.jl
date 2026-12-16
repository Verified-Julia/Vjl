# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

@library function Base.isqrt(a::ZZRingElem)::ZZRingElem
    @requires a >= 0
    @ensures result >= 0 && result * result <= a < (result + 1) * (result + 1)
end

@library function Nemo.isqrtrem(a::ZZRingElem)::Tuple{ZZRingElem,ZZRingElem}
    @requires a >= 0
    @ensures result[1] >= 0 && result[2] >= 0 && result[1] * result[1] + result[2] == a &&
             a < (result[1] + 1) * (result[1] + 1)
end
