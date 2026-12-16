# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function adopt_storage!(dest::Vector{Int64}, source::Vector{Int64})
    setfield!(dest, :ref, source.ref)
    return nothing
end

@library function adopt_storage!(dest::Vector{Int64}, source::Vector{Int64})::Nothing
    @requires length(dest) == length(source)
    @modifies dest
    @ensures dest == source
end

function read_after_adoption(v::Vector{Int64}, x::Int64)
    @requires length(v) == 1
    @ensures result == old(v)[1]
    work = copy(v)
    adopt_storage!(work, v)
    work[1] = x
    return v[1]
end
