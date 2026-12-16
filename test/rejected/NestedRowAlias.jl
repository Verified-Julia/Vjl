# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function extend!(rows::Vector{Vector{BigInt}}, x::Vector{BigInt}, a::BigInt)
    push!(x, a)
    return true
end

function append_arg(rows::Vector{Vector{BigInt}}, x::Vector{BigInt}, a::BigInt)
    @modifies x
    @requires length(x) < 1000
    @ensures length(x) == length(old(x)) + 1
    extend!(rows, x, a)
    return true
end
