# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function rs_error_positions(n::Int64, locator::Vector{UInt8})
    positions = Int64[]
    point = 0x01
    i = 1
    while i <= n
        if rs_eval(locator, rs_inv(point)) == 0x00
            push!(positions, i)
        end
        point = rs_mul(point, 0x02)
        i += 1
    end
    return positions
end

function rs_vandermonde_matrix(positions::Vector{Int64}, syndromes::Vector{UInt8})
    n = length(positions)
    width = n + 1
    matrix = fill(0x00, n * width)
    row = 0
    while row < n
        base = row * width
        col = 0
        while col < n
            exponent = (positions[col + 1] - 1) * (row + 1)
            matrix[base + col + 1] = rs_pow(0x02, exponent)
            col += 1
        end
        matrix[base + width] = syndromes[row + 1]
        row += 1
    end
    return matrix
end

function rs_apply_magnitudes(received::Vector{UInt8}, positions::Vector{Int64}, solution::Vector{UInt8})
    out = copy(received)
    n = length(positions)
    width = n + 1
    j = 0
    while j < n
        i = positions[j + 1]
        out[i] = xor(received[i], solution[(j + 1) * width])
        j += 1
    end
    return out
end

function rs_vandermonde_repair(received::Vector{UInt8}, syndromes::Vector{UInt8}, locator::Vector{UInt8})
    degree = rs_poly_degree(locator)
    if degree <= 0 || 2 * degree > length(syndromes)
        return copy(received)
    end
    positions = rs_error_positions(length(received), locator)
    if length(positions) != degree
        return copy(received)
    end
    matrix = rs_vandermonde_matrix(positions, syndromes)
    solution = rs_reduce_system(matrix, degree)
    if isempty(solution)
        return copy(received)
    end
    return rs_apply_magnitudes(received, positions, solution)
end
