# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function fits(::Type{T}, a::Integer) where {T <: Integer}
  @ensures result == (typemin(T) <= a <= typemax(T))
  return typemin(T) <= a <= typemax(T)
end

@instance fits(::Type{Int8}, ::Int64)
@instance fits(::Type{UInt8}, ::Int64)
@instance fits(::Type{UInt64}, ::Int64)
@instance fits(::Type{Int64}, ::UInt64)
@instance fits(::Type{Int64}, ::BigInt)
@instance fits(::Type{UInt64}, ::BigInt)
