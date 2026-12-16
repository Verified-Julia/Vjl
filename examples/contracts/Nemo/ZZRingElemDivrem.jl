# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

@library function Nemo.tdivrem(a::ZZRingElem, b::ZZRingElem)::Tuple{ZZRingElem,ZZRingElem}
    @requires b != 0
    @ensures result[1] == div(a, b) && result[2] == rem(a, b)
end

@library function Nemo.fdivrem(a::ZZRingElem, b::ZZRingElem)::Tuple{ZZRingElem,ZZRingElem}
    @requires b != 0
    @ensures result[1] == fld(a, b) && result[2] == mod(a, b)
end
