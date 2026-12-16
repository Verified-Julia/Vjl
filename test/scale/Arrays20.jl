# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function stamp!(a1::Vector{Int64}, a2::Vector{Int64}, a3::Vector{Int64}, a4::Vector{Int64},
                a5::Vector{Int64}, a6::Vector{Int64}, a7::Vector{Int64}, a8::Vector{Int64},
                a9::Vector{Int64}, a10::Vector{Int64}, a11::Vector{Int64}, a12::Vector{Int64},
                a13::Vector{Int64}, a14::Vector{Int64}, a15::Vector{Int64}, a16::Vector{Int64},
                a17::Vector{Int64}, a18::Vector{Int64}, a19::Vector{Int64}, a20::Vector{Int64})
    a1[1] = 1
    a5[1] = 5
    a10[1] = 10
    a15[1] = 15
    a20[1] = 20
    return nothing
end

function stamped(n::Int64)
    @requires 1 <= n <= 10
    @ensures result == 51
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
    a13 = zeros(Int64, n)
    a14 = zeros(Int64, n)
    a15 = zeros(Int64, n)
    a16 = zeros(Int64, n)
    a17 = zeros(Int64, n)
    a18 = zeros(Int64, n)
    a19 = zeros(Int64, n)
    a20 = zeros(Int64, n)
    stamp!(a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
           a19, a20)
    return a1[1] + a5[1] + a10[1] + a15[1] + a20[1]
end
