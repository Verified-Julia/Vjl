# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

"""
Hecke's orbits of square integer matrices on binary row vectors, with their VJL contracts.
The Nemo methods it calls are assumed through the library contracts of `NemoContracts`.
"""
module Orbmod2

using Nemo
using NemoContracts: matrix_encoding
using VJLContracts
using VJLContracts.Spec

include("specs.jl")
include("Algorithm.jl")
include("BitsetContract.jl")

@instance orbmod2(::Type{UInt64}, ::Vector{ZZMatrix})

end
