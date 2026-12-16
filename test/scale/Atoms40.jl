# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function spread(a1::Int64, a2::Int64, a3::Int64, a4::Int64, a5::Int64, a6::Int64, a7::Int64,
                a8::Int64, a9::Int64, a10::Int64, a11::Int64, a12::Int64, a13::Int64,
                a14::Int64, a15::Int64, a16::Int64, a17::Int64, a18::Int64, a19::Int64,
                a20::Int64, a21::Int64, a22::Int64, a23::Int64, a24::Int64, a25::Int64,
                a26::Int64, a27::Int64, a28::Int64, a29::Int64, a30::Int64, a31::Int64,
                a32::Int64, a33::Int64, a34::Int64, a35::Int64, a36::Int64, a37::Int64,
                a38::Int64, a39::Int64, a40::Int64)
    @requires 0 <= a1 <= a2 <= a3 <= a4 <= a5 <= a6 <= a7 <= a8 <= a9 <= a10 <= a11 <= a12 <=
              a13 <= a14 <= a15 <= a16 <= a17 <= a18 <= a19 <= a20 <= a21 <= a22 <= a23 <=
              a24 <= a25 <= a26 <= a27 <= a28 <= a29 <= a30 <= a31 <= a32 <= a33 <= a34 <=
              a35 <= a36 <= a37 <= a38 <= a39 <= a40 <= 2^40
    @ensures 0 <= result <= 2^41 && result == a40 - a1 + a20
    return a40 - a1 + a20
end
