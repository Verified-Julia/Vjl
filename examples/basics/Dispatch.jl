# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

struct Box
    x::Any
end

measure(x::Vector{Int64}) = length(x)
measure(x::Vector{Int32}) = 100
measure(x::Vector{Vector{Int64}}) = 200 + length(x)
measure(x::Int64) = 1
measure(x::Tuple{Int64,Int64}) = 2
measure(x::String) = 3
measure(x::Nothing) = 4

unbox(b::Box) = measure(b.x)::Int64

function chosen(v::Vector{Int64}, b::Bool, c::Bool)
    @ensures result == (b ? length(v) : c ? 1 : 2)
    x = b ? v : c ? 5 : (1, 2)
    return measure(x)
end

function boxed(v::Vector{Int64}, w::Vector{Int32})
    @requires length(v) < 1000
    @ensures result == length(v) + 100
    return unbox(Box(v)) + unbox(Box(w))
end

function nested(b::Bool)
    @ensures result == (b ? 200 : 4)
    return unbox(Box(b ? Vector{Int64}[] : nothing))
end

function labels(b::Bool)
    @ensures result == (b ? 3 : 4)
    return unbox(Box(b ? "label" : nothing))
end

function grown(v::Vector{Int64}, b::Bool)
    @requires length(v) < 100
    @ensures result == (b ? length(old(v)) + 1 : 0) && result == (b ? length(v) : 0)
    @modifies v
    x = b ? v : nothing
    if x isa Vector{Int64}
        push!(x, 0)
        return length(x)
    end
    return 0
end

function element_kind(b::Bool)
    @ensures result == (b ? 1 : 2)
    x = b ? Int64[] : UInt64[]
    return x isa Vector{Int64} ? 1 : 2
end
