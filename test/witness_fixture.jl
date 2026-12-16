# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function range_start(r::StepRange{Int64,Int64})
    @requires r.step > 0
    @ensures result == r.start
    return r.start
end

mutable struct Opaque
    c::Vector{BigInt}
end

Base.deepcopy_internal(::Opaque, ::IdDict) = throw(UndefRefError())
Base.Vector{BigInt}(x::Opaque) = copy(x.c)
term_count(x::Opaque) = length(x.c)

@model Opaque Vector{BigInt}

@library function term_count(x::Opaque)::Int64
    @ensures result == length(x)
end

function opaque_count(x::Opaque)
    @requires length(x) >= 1
    @ensures result == length(x)
    return term_count(x)
end
