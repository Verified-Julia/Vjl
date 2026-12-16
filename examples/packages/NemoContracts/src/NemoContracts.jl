# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

"""
Library contracts for Nemo, from `examples/contracts/Nemo`. Every contract here is an assumption; its
Lean laws are in `vjl/`, which links to `proofs/Nemo`.
"""
module NemoContracts

using Nemo
using VJLContracts

for file in ("ZZRingElem.jl", "ZZRingElemComparison.jl", "ZZRingElemDivrem.jl", "ZZRingElemGcd.jl",
             "ZZRingElemMachine.jl", "ZZRingElemSqrt.jl", "ZZMatrix.jl")
    include(joinpath(@__DIR__, "..", "..", "..", "contracts", "Nemo", file))
end

end
