# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function updated(k::K, q::K, v::V, w::V) where {K,V}
    d = Dict{K,V}()
    initial = (length(d), haskey(d, k), get(d, k, w))
    d[k] = v
    first = d[k]
    d[q] = v
    same = setindex!(d, w, q) === d
    return (initial, first, same, length(d), haskey(d, q), d[k], d[q], get(d, k, v))
end

function aliased_update!(d::Dict{K,V}, alias::Dict{K,V}, k::K, q::K, v::V) where {K,V}
    d[k] = v
    before = get(alias, k, v)
    return (setindex!(alias, before, q), d === alias, d[q])
end

function lookup(k::K, q::K, v::V) where {K,V}
    d = Dict{K,V}()
    d[k] = v
    return d[q]
end

function caught(k::K, q::K, v::V, fallback::V) where {K,V}
    d = Dict{K,V}()
    alias = d
    alias[k] = v
    value = try
        d[q]
    catch
        fallback
    end
    return (value, length(d), get(d, k, fallback))
end

function put_and_read!(d::Dict{K,V}, key::K, value::V) where {K,V}
    d[key] = value
    return (length(d), d[key])
end

const CASES = Any[]
for (k, q, v, w) in ((Int64(-4), Int64(9), Int64(0), Int64(-8)),
                     (typemax(UInt8), UInt8(0), typemin(Int32), typemax(Int32)))
    for query in (k, q)
        push!(CASES, (updated, (k, query, v, w)), (lookup, (k, query, v)), (caught, (k, query, v, w)))
        d = Dict(k => v)
        push!(CASES, (aliased_update!, (d, d, k, query, w)), (aliased_update!, (d, copy(d), k, query, w)))
    end
end

let d = Dict{Int64,Int128}(k => Int128(k) for k in 1:96)
    for k in 1:2:95
        delete!(d, k)
    end
    @assert d.ndel > 0
    push!(CASES, (put_and_read!, (d, Int64(2), typemax(Int128))),
                 (put_and_read!, (copy(d), Int64(1), typemin(Int128))))
    sparse = sizehint!(Dict{Int64,Int128}(), 4096)
    push!(CASES, (put_and_read!, (sparse, Int64(1), Int128(7))))
end

let slots = Int64(2)^58, bytes = Base.elsize(Vector{Int128})
    @assert Base.maxallowedprobe == 16 && Base.maxprobeshift == 6
    @assert big(slots) * bytes == big(2)^62
    @assert slots >> Base.maxprobeshift == 2^52
    count = fld(2 * slots, 3) + 1
    @assert 3 * count > 2 * slots
    @assert big(Base._tablesz(2 * count)) * bytes == big(2)^63
end
