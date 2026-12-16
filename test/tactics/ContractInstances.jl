# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

const T = UInt8

unused(list::Vector) = length(list)

@spec byte_limit(x::UInt64) = typemax(T)

function wordlimit(x::T) where {T <: Unsigned}
    @ensures result == typemax(T)
    @ensures byte_limit(UInt64(0)) == 255
    return typemax(T)
end

@instance wordlimit(::UInt16)
@instance wordlimit(::UInt64)

function firstword(::Type{T}, values::Vector{T}) where {T <: Unsigned}
    @requires !isempty(values)
    @ensures result == T(values[1])
    return values[1]
end

@instance firstword(::Type{UInt64}, ::Vector{UInt64})

function tuple_size(xs::NTuple{N,Int64}) where {N}
    @ensures result == N
    return length(xs)
end

@instance tuple_size(::NTuple{3,Int64})

function checked_dimension(n::Int64)
    @requires n <= 63
    @ensures result == n
    n > 63 && throw(ArgumentError("dimension $n exceeds the limit for $UInt64"))
    return n
end
