# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function rs_pivot_row(matrix::Vector{UInt8}, n::Int64, col::Int64)
    width = n + 1
    row = col
    while row <= n
        if matrix[(row - 1) * width + col] != 0x00
            return row
        end
        row += 1
    end
    return 0
end

function rs_eliminate(matrix::Vector{UInt8}, n::Int64, col::Int64, pivot::Int64)
    width = n + 1
    lead = (pivot - 1) * width
    inverse = rs_inv(matrix[lead + col])
    reduced = zeros(UInt8, length(matrix))
    row = 1
    while row <= n
        base = (row - 1) * width
        source = row == pivot ? (col - 1) * width : base
        scale = row == col ? inverse : rs_mul(matrix[source + col], inverse)
        j = 1
        while j <= width
            entry = rs_mul(scale, matrix[lead + j])
            reduced[base + j] = row == col ? entry : xor(matrix[source + j], entry)
            j += 1
        end
        row += 1
    end
    return reduced
end

function rs_reduce_system(matrix::Vector{UInt8}, n::Int64)
    reduced = copy(matrix)
    col = 1
    while col <= n
        pivot = rs_pivot_row(reduced, n, col)
        if pivot == 0
            return UInt8[]
        end
        reduced = rs_eliminate(reduced, n, col, pivot)
        col += 1
    end
    return reduced
end

function rs_pgz_try(syndromes::Vector{UInt8}, degree::Int64)
    width = degree + 1
    matrix = fill(0x00, degree * width)
    i = 1
    while i <= degree
        base = (i - 1) * width
        j = 1
        while j <= degree
            matrix[base + j] = syndromes[i + j - 1]
            j += 1
        end
        matrix[base + width] = syndromes[i + degree]
        i += 1
    end
    solution = rs_reduce_system(matrix, degree)
    if isempty(solution)
        return UInt8[]
    end
    locator = fill(0x00, width)
    locator[1] = 0x01
    j = 1
    while j <= degree
        locator[j + 1] = solution[(width - j) * width]
        j += 1
    end
    return locator
end

function rs_pgz_locator(syndromes::Vector{UInt8})
    degree = length(syndromes) ÷ 2
    while degree > 0
        locator = rs_pgz_try(syndromes, degree)
        if !isempty(locator)
            return locator
        end
        degree -= 1
    end
    return UInt8[0x01]
end

include("Vandermonde.jl")
