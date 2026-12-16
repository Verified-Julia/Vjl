# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

include("ReedSolomon/Field.jl")
include("ReedSolomon/Code.jl")
include("ReedSolomon/Polynomial.jl")
include("ReedSolomon/PGZ.jl")
include("ReedSolomon/BerlekampMassey.jl")
include("ReedSolomon/Sugiyama.jl")
include("ReedSolomon/Forney.jl")

@spec rs_parameters(received::Vector{UInt8}, k::Int64) = 1 <= k <= length(received) <= 255

function rs_pgz(received::Vector{UInt8}, k::Int64)
    @requires rs_parameters(received, k)
    @ensures rs_corrects(received, k, result)
    s = rs_syndromes(received, k)
    return rs_vandermonde_repair(received, s, rs_pgz_locator(s))
end

function rs_berlekamp_massey(received::Vector{UInt8}, k::Int64)
    @requires rs_parameters(received, k)
    @ensures rs_corrects(received, k, result)
    s = rs_syndromes(received, k)
    return rs_vandermonde_repair(received, s, rs_bm_locator(s))
end

function rs_sugiyama(received::Vector{UInt8}, k::Int64)
    @requires rs_parameters(received, k)
    @ensures rs_corrects(received, k, result)
    s = rs_syndromes(received, k)
    return rs_forney_repair(received, s, rs_sugiyama_locator(s))
end

function rs_forney(received::Vector{UInt8}, k::Int64)
    @requires rs_parameters(received, k)
    @ensures rs_corrects(received, k, result)
    s = rs_syndromes(received, k)
    return rs_forney_repair(received, s, rs_bm_locator(s))
end
