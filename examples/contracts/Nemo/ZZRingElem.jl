# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

using Nemo

@model ZZRingElem BigInt

@library function Nemo.ZZRingElem()::ZZRingElem
    @ensures result == 0
end

@library function Nemo.ZZRingElem(x::Int64)::ZZRingElem
    @ensures result == x
end

@library function Nemo.ZZRingElem(x::UInt64)::ZZRingElem
    @ensures result == x
end

@library function Nemo.ZZRingElem(x::BigInt)::ZZRingElem
    @ensures result == x
end

@library function Base.BigInt(a::ZZRingElem)::BigInt
    @ensures result == a
end

@library function Base.:-(a::ZZRingElem)::ZZRingElem
    @ensures result == -a
end

@library function Base.abs(a::ZZRingElem)::ZZRingElem
    @ensures result == abs(a)
end

@library function Base.sign(a::ZZRingElem)::ZZRingElem
    @ensures result == (a > 0 ? big(1) : (a < 0 ? big(-1) : big(0)))
end

@library function Base.iszero(a::ZZRingElem)::Bool
    @ensures result == (a == 0)
end

@library function Base.isone(a::ZZRingElem)::Bool
    @ensures result == (a == 1)
end

@library function Nemo.is_negative(a::ZZRingElem)::Bool
    @ensures result == (a < 0)
end

@library function Nemo.is_positive(a::ZZRingElem)::Bool
    @ensures result == (a > 0)
end

@library function Base.isodd(a::ZZRingElem)::Bool
    @ensures result == isodd(a)
end

@library function Base.:+(a::ZZRingElem, b::ZZRingElem)::ZZRingElem
    @ensures result == a + b
end

@library function Base.:-(a::ZZRingElem, b::ZZRingElem)::ZZRingElem
    @ensures result == a - b
end

@library function Base.:*(a::ZZRingElem, b::ZZRingElem)::ZZRingElem
    @ensures result == a * b
end

@library function Base.:+(a::ZZRingElem, b::Int64)::ZZRingElem
    @ensures result == a + b
end

@library function Base.:+(a::Int64, b::ZZRingElem)::ZZRingElem
    @ensures result == a + b
end

@library function Base.:-(a::ZZRingElem, b::Int64)::ZZRingElem
    @ensures result == a - b
end

@library function Base.:-(a::Int64, b::ZZRingElem)::ZZRingElem
    @ensures result == a - b
end

@library function Base.:*(a::ZZRingElem, b::Int64)::ZZRingElem
    @ensures result == a * b
end

@library function Base.:*(a::Int64, b::ZZRingElem)::ZZRingElem
    @ensures result == a * b
end

@library function Base.:+(a::ZZRingElem, b::UInt64)::ZZRingElem
    @ensures result == a + b
end

@library function Base.:+(a::UInt64, b::ZZRingElem)::ZZRingElem
    @ensures result == a + b
end

@library function Base.:-(a::ZZRingElem, b::UInt64)::ZZRingElem
    @ensures result == a - b
end

@library function Base.:-(a::UInt64, b::ZZRingElem)::ZZRingElem
    @ensures result == a - b
end

@library function Base.:*(a::ZZRingElem, b::UInt64)::ZZRingElem
    @ensures result == a * b
end

@library function Base.:*(a::UInt64, b::ZZRingElem)::ZZRingElem
    @ensures result == a * b
end

@library function Base.div(a::ZZRingElem, b::ZZRingElem)::ZZRingElem
    @requires b != 0
    @ensures result == div(a, b)
end

@library function Nemo.div(a::ZZRingElem, b::ZZRingElem)::ZZRingElem
    @requires b != 0
    @ensures result == fld(a, b)
end

@library function Nemo.tdiv(a::ZZRingElem, b::ZZRingElem)::ZZRingElem
    @requires b != 0
    @ensures result == div(a, b)
end

@library function Nemo.fdiv(a::ZZRingElem, b::ZZRingElem)::ZZRingElem
    @requires b != 0
    @ensures result == fld(a, b)
end

@library function Base.mod(a::ZZRingElem, b::ZZRingElem)::ZZRingElem
    @requires b != 0
    @ensures result == mod(a, b)
end

@library function Nemo.is_divisible_by(a::ZZRingElem, b::ZZRingElem)::Bool
    @requires b != 0
    @ensures result == (mod(a, b) == 0)
end
