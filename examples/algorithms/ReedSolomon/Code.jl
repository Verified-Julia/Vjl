# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

@spec function rs_eval_from(word::Vector{UInt8}, point::UInt8, i::Int64)
    @decreases length(word) - i + 1
    return i > length(word) ? 0x00 :
        xor(word[i], rs_field_mul(point, rs_eval_from(word, point, i + 1)))
end

@spec rs_codeword(word::Vector{UInt8}, k::Int64) =
    all(j -> rs_eval_from(word, rs_field_pow(0x02, j), 1) == 0x00, 1:length(word)-k)

@spec rs_distance(x::Vector{UInt8}, y::Vector{UInt8}) = count(i -> x[i] != y[i], eachindex(x))

@spec rs_word(number::BigInt, n::Int64) =
    [UInt8(mod(fld(number, big(256)^(i-1)), 256)) for i in 1:n]

@spec rs_restores(x::Vector{UInt8}, received::Vector{UInt8}, out::Vector{UInt8}, k::Int64) =
    !rs_codeword(x, k) || 2 * rs_distance(x, received) > length(received) - k || out == x

@spec function rs_corrects(received::Vector{UInt8}, k::Int64, out::Vector{UInt8})
    n = length(received)
    return all(u -> rs_restores(rs_word(u, n), received, out, k), big(0):big(256)^n-1)
end

function rs_eval(word::Vector{UInt8}, point::UInt8)
    value = 0x00
    i = length(word)
    while i > 0
        value = xor(word[i], rs_mul(point, value))
        i -= 1
    end
    return value
end

function rs_syndromes(received::Vector{UInt8}, k::Int64)
    count = 2 * ((length(received) - k) ÷ 2)
    syndromes = fill(0x00, count)
    point = 0x01
    j = 0
    while j < count
        j += 1
        point = rs_mul(point, 0x02)
        syndromes[j] = rs_eval(received, point)
    end
    return syndromes
end
