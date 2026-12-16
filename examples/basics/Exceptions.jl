# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function first_failure(v::Vector{Int64}, i::Int64, b::Int64, key::UInt8)
    @requires i > typemin(Int64)
    @ensures result == -1 || result == (1 <= i <= length(v) ? Int64(key) : -i)
    d = Dict{UInt8,Int64}()
    try
        x = v[i]
        div(x, b)
        d[key]
        return 0
    catch e
        e isa BoundsError && return -(e.i::Tuple{Int64})[1]
        e isa KeyError && return Int64(e.key::UInt8)
        return -1
    end
end

function remainder_or_flag(a::Int64, b::Int64)
    @ensures result == (b == 0 ? -1 : rem(a, b))
    try
        return rem(a, b)
    catch e
        return e === DivideError() ? -1 : -2
    end
end

function thrown_key(k::Int64, b::Int64)
    @ensures result == -1 || result == k
    try
        div(1, b)
        throw(KeyError(k))
    catch e
        e isa KeyError && return e.key::Int64
        return -1
    end
end

function error_message(n::Int64, v::Vector{Int64})
    @ensures result == 4 || result == (n <= 0 ? 2 : 1)
    try
        n > 0 || error("not positive")
        v[n]
        return 1
    catch e
        e isa ErrorException && return e.msg == "not positive" ? 2 : 3
        return 4
    end
end

function allocation_size(n::Int64)
    @requires n >= 0
    @ensures result == 3 || result == (n <= div(typemax(Int64), 8) ? 1 : 2)
    try
        Vector{Int64}(undef, n)
        return 1
    catch e
        e isa ArgumentError &&
            e.msg == "invalid GenericMemory size: the number of elements is either negative or too large for system address width" &&
            return 2
        return 3
    end
end

function narrow(x::Int64)
    @ensures result == (-128 <= x <= 127 ? x : 1000)
    try
        return Int64(Int8(x))
    catch e
        return e isa InexactError ? 1000 : 2000
    end
end

function negative_root(x::Float64, n::Int64)
    @ensures result == 4 || result == (x < 0.0 ? 2 : 1)
    try
        sqrt(x)
        Int8(n)
        return 1
    catch e
        e isa DomainError && return (e.val::Float64) == x ? 2 : 3
        return 4
    end
end

function outer_after_inner(v::Vector{Int64}, i::Int64, b::Int64)
    @ensures result == 2 || result == (1 <= i <= length(v) ? 0 : 1)
    try
        try
            v[i]
            return 0
        catch
            try
                div(1, b)
            catch
            end
            rethrow()
        end
    catch e
        return e isa BoundsError ? 1 : 2
    end
end
