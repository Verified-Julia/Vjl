# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function rs_error_evaluator(syndromes::Vector{UInt8}, locator::Vector{UInt8})
    evaluator = zeros(UInt8, length(syndromes))
    k = 0
    while k < length(syndromes)
        evaluator[k + 1] = rs_poly_coeff_product(syndromes, locator, k)
        k += 1
    end
    return evaluator
end

function rs_locator_derivative(locator::Vector{UInt8})
    n = max(length(locator) - 1, 0)
    derivative = zeros(UInt8, n)
    k = 1
    while k <= n
        if isodd(k)
            derivative[k] = locator[k + 1]
        end
        k += 1
    end
    return derivative
end

function rs_forney_symbol(y::UInt8, z::UInt8, locator::Vector{UInt8},
                         evaluator::Vector{UInt8}, derivative::Vector{UInt8})
    if rs_eval(locator, z) != 0x00
        return y
    end
    denominator = rs_eval(derivative, z)
    if denominator == 0x00
        return y
    end
    return xor(y, rs_mul(rs_eval(evaluator, z), rs_inv(denominator)))
end

function rs_forney_repair(received::Vector{UInt8}, syndromes::Vector{UInt8}, locator::Vector{UInt8})
    evaluator = rs_error_evaluator(syndromes, locator)
    derivative = rs_locator_derivative(locator)
    corrected = copy(received)
    inverse_generator = rs_inv(0x02)
    z = 0x01
    i = 1
    while i <= length(received)
        corrected[i] = rs_forney_symbol(received[i], z, locator, evaluator, derivative)
        z = rs_mul(z, inverse_generator)
        i += 1
    end
    return corrected
end
