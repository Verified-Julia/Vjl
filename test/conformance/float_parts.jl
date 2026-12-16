# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

parts(x::Float64) = Base.decompose(x)
from_bits(x::UInt64) = reinterpret(Float64, x)
from_int(x::Int64) = Float64(x)

const words = UInt64[0, 1, 0x000fffffffffffff, 0x0010000000000000, 0x3ff0000000000000,
                     0x7fefffffffffffff, 0x7ff0000000000000, 0x7ff0000000000001, 0x7ff8000000000123]
const signed_words = [words; words .| 0x8000000000000000]
const CASES = vcat([(parts, (reinterpret(Float64, w),)) for w in signed_words],
                   [(from_bits, (w,)) for w in signed_words],
                   [(from_int, (n,)) for n in (typemin(Int64), -(2^53 + 1), -1, 0, 1, 2^53 - 1,
                                                2^53, 2^53 + 1, 2^53 + 2, 2^53 + 3, typemax(Int64))])
