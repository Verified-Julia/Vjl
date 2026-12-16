# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function rs_sugiyama_locator(syndromes::Vector{UInt8})
    count = length(syndromes)
    radius = div(count, 2)
    if radius == 0
        return UInt8[0x01]
    end
    upper = rs_poly_monomial(count, 0x01)
    remainder = syndromes[1:rs_poly_degree(syndromes)+1]
    upper_locator = UInt8[]
    locator = UInt8[0x01]
    while length(remainder) > radius
        shift = length(upper) - length(remainder)
        scale = rs_mul(upper[end], rs_inv(remainder[end]))
        reduced = rs_poly_axpy(upper, remainder, scale, shift)
        reduced_locator = rs_poly_axpy(upper_locator, locator, scale, shift)
        if length(reduced) < length(remainder)
            upper = remainder
            upper_locator = locator
            remainder = reduced
            locator = reduced_locator
        else
            upper = reduced
            upper_locator = reduced_locator
        end
    end
    if isempty(locator) || locator[1] == 0x00
        return UInt8[]
    end
    return rs_poly_axpy(UInt8[], locator, rs_inv(locator[1]), 0)
end
