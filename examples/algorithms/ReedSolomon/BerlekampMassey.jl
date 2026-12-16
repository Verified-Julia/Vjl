# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function rs_bm_locator(syndromes::Vector{UInt8})
    count = length(syndromes)
    locator = UInt8[0x01]
    previous = UInt8[0x01]
    previous_discrepancy = 0x01
    span = 0
    shift = 1
    n = 0
    while n < count
        discrepancy = rs_poly_coeff_product(locator, syndromes, n)
        if discrepancy != 0x00
            scale = rs_mul(discrepancy, rs_inv(previous_discrepancy))
            next = rs_poly_axpy(locator, previous, scale, shift)
            if 2 * span <= n
                previous = locator
                previous_discrepancy = discrepancy
                shift = 0
                span = n + 1 - span
            end
            locator = next
        end
        shift += 1
        n += 1
    end
    return locator
end
