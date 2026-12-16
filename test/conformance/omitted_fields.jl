# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

mutable struct DeferredField{T}
    sequence::Int64
    value::T
    DeferredField{T}(sequence::Int64) where T = new(sequence)
    DeferredField{T}(sequence::Int64, value::T) where T = new(sequence, value)
end

mutable struct AtomicChoice
    @atomic value::Union{Nothing,Int64}
    AtomicChoice() = new()
end

struct Sample
    tick::Int64
    level::Float64
end

mutable struct Pending
    id::Int64
    count::UInt8
    window::Tuple{Int64,Int64}
    sample::Sample
    label::String
    ready::Bool
    Pending(id::Int64) = new(id)
end

function filled_later(n::Int64)
    p = Pending(n)
    p.count = 0x03
    p.window = (n, -n)
    p.sample = Sample(n, 0.25)
    p.ready = n > 0
    labelled = read_field_label(p)
    p.label = "x"
    return (p, labelled, isdefined(p, :window), isdefined(p, :label))
end

function read_field_label(p)
    try
        p.label
        return true
    catch
        return false
    end
end

function read_field(cell)
    try
        cell.value
        return true
    catch
        return false
    end
end

function constructed_fields(n::Int64)
    unit = DeferredField{Nothing}(n)
    boxed = DeferredField{String}(n)
    inline = DeferredField{Tuple{String,Int64}}(n)
    full = DeferredField{Int64}(n, n)
    return (unit, read_field(boxed), read_field(inline), full.value, AtomicChoice())
end

const CASES = [(constructed_fields, (7,)), (filled_later, (5,)), (filled_later, (-2,))]
