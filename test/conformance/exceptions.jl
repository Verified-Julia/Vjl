# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

mutable struct Slot
    x::Vector{Int64}
    Slot() = new()
end

function bounds_index(v::Vector{Int64}, i::Int64)
    try
        return (v[i], false, 0)
    catch e
        return (0, e isa BoundsError, (e.i::Tuple{Int64})[1])
    end
end

function bounds_store(v::Vector{Int64}, i::Int64)
    try
        v[i] = 5
        return (false, 0)
    catch e
        return (e isa BoundsError, (e.i::Tuple{Int64})[1])
    end
end

function bounds_ends(v::Vector{Int64})
    a = try
        first(v)
        0
    catch e
        (e.i::Tuple{Int64})[1]
    end
    b = try
        last(v)
        0
    catch e
        (e.i::Tuple{Int64})[1] + 10
    end
    return (a, b)
end

function bounds_slice(v::Vector{Int64}, lo::Int64, hi::Int64)
    try
        return (length(v[lo:hi]), false, 0)
    catch e
        return (-1, e isa BoundsError, 0)
    end
end

function divide(a::Int64, b::Int64)
    try
        return (div(a, b), rem(a, b), fld(a, b), mod(a, b), false)
    catch e
        return (0, 0, 0, 0, e === DivideError())
    end
end

function divide_big(a::BigInt, b::BigInt)
    try
        return (div(a, b) == 0, false)
    catch e
        return (false, e isa DivideError)
    end
end

function negative_power(n::Int64)
    try
        return (big(3)^n == 0, false, 0)
    catch e
        return (false, e isa DomainError && e.msg == "`y` cannot be negative.", e.val::Int64)
    end
end

function negative_root(x::Float64)
    try
        return (sqrt(x), false, 0.0)
    catch e
        return (0.0, e isa DomainError, e.val::Float64)
    end
end

function missing_entry(k::Int64)
    d = Dict{Int64,Int64}()
    d[1] = 2
    try
        return (d[k], false, 0)
    catch e
        return (0, e isa KeyError, e.key::Int64)
    end
end

function narrowing(x::Int64)
    try
        return (Int64(Int8(x)), false)
    catch e
        return (0, e isa InexactError)
    end
end

function argument_messages(v::Vector{Int64}, n::Int64)
    a = try
        pop!(v)
        false
    catch e
        e isa ArgumentError && e.msg == "array must be non-empty"
    end
    b = try
        maximum(v)
        false
    catch e
        e isa ArgumentError && e.msg == "reducing over an empty collection is not allowed; consider supplying `init` to the reducer"
    end
    c = try
        Vector{Int16}(undef, n)
        false
    catch e
        e isa ArgumentError && e.msg == "invalid GenericMemory size: the number of elements is either negative or too large for system address width"
    end
    return (a, b, c)
end

function error_text(n::Int64)
    try
        n > 0 && error("positive")
        return (false, false)
    catch e
        return (e isa ErrorException, e.msg == "positive")
    end
end

function undefined_reference(n::Int64)
    s = Slot()
    n > 0 && (s.x = [n])
    try
        return (length(s.x), false)
    catch e
        return (0, e === UndefRefError())
    end
end

function matrix_index(m::Matrix{Int64}, i::Int64, j::Int64)
    try
        m[i, j]
        return (0, 0)
    catch e
        return e.i::Tuple{Int64,Int64}
    end
end

function matrix_linear(m::Matrix{Int64}, i::Int64)
    try
        m[i]
        return 0
    catch e
        return (e.i::Tuple{Int64})[1]
    end
end

function matrix_dimension(m::Matrix{Int64}, d::Int64)
    try
        return (size(m, d), false)
    catch e
        return (0, e isa BoundsError && e.a::Tuple{Int64,Int64} == size(m) && e.i == d)
    end
end

function rethrow_outer(v::Vector{Int64}, i::Int64, b::Int64)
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
        e isa DivideError && return 3
        return e isa BoundsError ? 1 : 2
    end
end

function uncaught_index(v::Vector{Int64}, i::Int64)
    return v[i]
end

const CASES = Any[
    (bounds_index, ([1, 2, 3], 2)),
    (bounds_index, ([1, 2, 3], 4)),
    (bounds_index, ([1, 2, 3], -7)),
    (bounds_store, (Int64[], 1)),
    (bounds_store, ([1], 0)),
    (bounds_ends, (Int64[],)),
    (bounds_ends, ([4],)),
    (bounds_slice, ([1, 2, 3], 2, 5)),
    (bounds_slice, ([1, 2, 3], 0, 1)),
    (bounds_slice, ([1, 2, 3], 2, 3)),
    (divide, (7, 2)),
    (divide, (7, 0)),
    (divide, (typemin(Int64), -1)),
    (divide_big, (big(5), big(0))),
    (divide_big, (big(5), big(7))),
    (negative_power, (-2,)),
    (negative_power, (2,)),
    (negative_root, (-4.0,)),
    (negative_root, (4.0,)),
    (missing_entry, (1,)),
    (missing_entry, (9,)),
    (narrowing, (100,)),
    (narrowing, (300,)),
    (argument_messages, (Int64[], -1)),
    (argument_messages, (Int64[], 2^62)),
    (argument_messages, ([3], 2)),
    (error_text, (1,)),
    (error_text, (0,)),
    (undefined_reference, (0,)),
    (undefined_reference, (4,)),
    (matrix_index, ([1 2; 3 4], 3, 1)),
    (matrix_index, ([1 2; 3 4], 2, 2)),
    (matrix_linear, ([1 2; 3 4], 7)),
    (matrix_dimension, ([1 2; 3 4], 0)),
    (matrix_dimension, ([1 2; 3 4], 3)),
    (rethrow_outer, ([1], 2, 0)),
    (rethrow_outer, ([1], 2, 1)),
    (rethrow_outer, ([1], 1, 0)),
    (uncaught_index, ([1], 3)),
]
