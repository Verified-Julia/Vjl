# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function many!(a1::Vector{Int64}, a2::Vector{Int64}, a3::Vector{Int64}, a4::Vector{Int64},
               a5::Vector{Int64}, a6::Vector{Int64}, a7::Vector{Int64}, a8::Vector{Int64},
               a9::Vector{Int64}, a10::Vector{Int64}, a11::Vector{Int64}, a12::Vector{Int64})
    a1[1] = 1
    return nothing
end

function caller(n::Int64)
    @requires 1 <= n <= 10
    @ensures result == 0
    a1 = zeros(Int64, n)
    a2 = zeros(Int64, n)
    a3 = zeros(Int64, n)
    a4 = zeros(Int64, n)
    a5 = zeros(Int64, n)
    a6 = zeros(Int64, n)
    a7 = zeros(Int64, n)
    a8 = zeros(Int64, n)
    a9 = zeros(Int64, n)
    a10 = zeros(Int64, n)
    a11 = zeros(Int64, n)
    a12 = zeros(Int64, n)
    many!(a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12)
    return 0
end
