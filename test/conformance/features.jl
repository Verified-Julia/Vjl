# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

va(xs::Int64...) = xs[1] + length(xs)
call_va(a::Int64) = va(a, 2, 3) + va(a)
va_fixed(a::Int64, rest::Int64...) = a - rest[2]
call_va_fixed(a::Int64) = va_fixed(a, 10, 20)
splat(t::Tuple{Int64,Int64,Int64}) = va(t...)
add3(a::Int64, b::Int64, c::Int64) = a + 2b + 3c
splat_fixed(t::Tuple{Int64,Int64}, c::Int64) = add3(t..., c)

kw(a::Int64; scale::Int64 = 2, shift::Int64 = 0) = a * scale + shift
call_kw(a::Int64) = kw(a; scale = 3) + kw(a) + kw(a; shift = 1, scale = 5)

function closure(a::Int64)
    f = x -> x + a
    return f(1) + f(2)
end
twice(f, x::Int64) = f(f(x))
higher_order(a::Int64) = twice(x -> 3x + a, 1) + twice(abs, -a)
struct Scale
    k::Int64
end
(s::Scale)(x::Int64) = s.k * x
callable(k::Int64, x::Int64) = Scale(k)(x) + twice(Scale(k), x)

fmul(a::Float64, b::Float64) = a * b + 1.5
fdiv(a::Float64, b::Float64) = a / b - b
fcmp(a::Float64, b::Float64) = (a < b, a <= b, a == b, a != b, a > b, a >= b, isequal(a, b))
fmisc(a::Float64) = (abs(a), -a, isnan(a), isfinite(a))
froot(a::Float64) = sqrt(a)
fint(n::Int64) = Float64(n) / 3.0
function fsum(v::Vector{Float64})
    s = 0.0
    for x in v
        s += x
    end
    return s
end

sign_name(n::Int64) = n > 0 ? "pos" : n < 0 ? "neg" : "zero"
greet(a::String, b::String) = a * ", " * b
same_text(a::String, b::String) = (a == b, length(a))

struct Oops
    code::Int64
end
struct Other end
function caught_value(v::Vector{Int64}, i::Int64)
    try
        i == 0 && throw(Oops(7))
        i == -1 && throw(Other())
        i == -2 && throw(i)
        return v[i]
    catch e
        e isa Oops && return e.code
        e isa Other && return 100
        e isa Int64 && return e
        return -1
    end
end
thrower(i::Int64) = i > 0 ? throw(Oops(i)) : i
function caught_callee(i::Int64)
    try
        return thrower(i)
    catch e
        return e isa Oops ? e.code + 1000 : -5
    end
end
function caught_nested(i::Int64)
    try
        try
            i == 1 && throw(Oops(1))
            i == 2 && throw(Other())
            return 0
        catch e
            e isa Oops && throw(Oops(e.code + 10))
            return 50
        end
    catch e2
        return e2 isa Oops ? e2.code : -9
    end
end
function caught_unused(v::Vector{Int64}, i::Int64)
    try
        return v[i]
    catch e
        return -3
    end
end

function stale_exception(i::Int64)
    r = 0
    e = 0
    try
        throw(1)
    catch e
        if e isa Int64
            r += 1
        end
    end
    try
        i == 0 ? throw(2) : error("boom")
    catch e
        if e isa Int64
            r += 1
        end
    end
    return r
end
function empty_tuple(p::Tuple{Tuple{},Int64}, b::Bool)
    y = b ? p : (true, 1)
    return y isa Tuple{Tuple{},Int64} ? 1 : 0
end
function loop_exception(n::Int64)
    r = 0
    for k in 1:n
        try
            k == 2 ? error("x") : throw(k)
        catch e
            if e isa Int64
                r += e
            end
        end
    end
    return r
end

function push_then_fail(v::Vector{Int64})
    push!(v, 1)
    error("x")
end
function effect_before_throw(v::Vector{Int64})
    try
        push_then_fail(v)
    catch
    end
    return length(v)
end
mutable struct Cell0
    n::Int64
end
function bump_then_fail(c::Cell0, k::Int64)
    c.n += k
    k > 0 ? error("pos") : error("neg")
end
function field_before_throw(k::Int64)
    c = Cell0(5)
    try
        bump_then_fail(c, k)
    catch
    end
    return c.n
end
function inbounds_read(v::Vector{Int64}, i::Int64)
    return @inbounds v[i]
end

struct Unit0 end
pick2(t::Tuple{Int64,Int64}) = 1
pick2(t::Tuple{Bool,Bool}) = 2
tuple_kind(b::Bool) = pick2(b ? (1, 2) : (true, false))
tuple_isa(b::Bool) = (x = b ? (1, 2) : (true, false); x isa Tuple{Int64,Int64} ? 1 : 2)
nested_isa(b::Bool) = (x = b ? ((1, true), 2) : ((1, 2), 2); x isa Tuple{Tuple{Int64,Bool},Int64} ? 1 : 2)
single_isa(b::Bool) = (x = b ? Unit0() : 1; x isa Unit0 ? 1 : 2)
single_egal(b::Bool) = (x = b ? Unit0() : 1; x === Unit0())
function single_assert(b::Bool)
    x = b ? Unit0() : nothing
    try
        x::Unit0
        return 1
    catch
        return 2
    end
end
function tuple_assert(b::Bool)
    x = b ? (1, 2) : (true, false)
    try
        y = x::Tuple{Bool,Bool}
        return y[1] ? 3 : 4
    catch
        return 2
    end
end

maybe(x::Union{Nothing,Int64}) = x === nothing ? 0 : x + 1
describe(x::Union{Int64,Bool}) = x isa Bool ? 1 : 2

function recover(v::Vector{Int64}, i::Int64, d::Int64)
    r = 0
    try
        r += v[i]
    catch
        r -= 1000
    end
    try
        r += div(100, d) + mod(7, d)
    catch
        r -= 2000
    end
    try
        r += Int8(i * 100)
    catch
        r -= 4000
    end
    try
        v[i + 1] = pop!(v)
    catch
        r -= 8000
    end
    return r
end
function checked(n::Int64)
    try
        n < 0 && throw(DomainError(n))
        n == 7 && error("unlucky")
        return n + 1
    catch
        return -1
    end
end
positive(n::Int64) = n > 0 ? n : throw(ArgumentError("not positive"))
function nested(v::Vector{Int64}, n::Int64)
    total = 0
    for i in 1:n
        try
            total += positive(i - 2)
            push!(v, i)
        catch
            total -= 1
        finally
            push!(v, 0)
        end
    end
    return total
end
uncaught(n::Int64) = positive(n) + 1
function guarded(n::Int64)
    try
        return div(10, n)
    catch
        return -1
    end
end
function cleanup(v::Vector{Int64}, n::Int64)
    try
        push!(v, n)
    finally
        push!(v, 0)
    end
    return length(v)
end

const F = [0.0, -0.0, 1.0, -1.5, 0.1, 1e300, -1e300, 5e-324, Inf, -Inf, NaN, 3.0]
const CASES = Any[]
for a in Int64[-4, 0, 5]
    push!(CASES, (call_va, (a,)), (call_va_fixed, (a,)), (call_kw, (a,)), (closure, (a,)),
          (higher_order, (a,)), (callable, (a, 7)), (sign_name, (a,)), (fint, (a,)),
          (maybe, (a,)), (describe, (a,)), (cleanup, ([1, 2], a)))
    push!(CASES, (guarded, (a,)))
    for d in Int64[0, 3], v in (Int64[], Int64[7], Int64[1, 2, 3])
        push!(CASES, (recover, (copy(v), a, d)), (recover, (copy(v), 1, d)))
    end
    push!(CASES, (checked, (a,)), (uncaught, (a,)), (nested, (Int64[], a)))
end
push!(CASES, (checked, (7,)), (splat, ((1, 2, 3),)), (splat_fixed, ((1, 2), 3)), (maybe, (nothing,)),
      (describe, (true,)), (greet, ("hello", "world")), (same_text, ("abc", "abc")),
      (same_text, ("abc", "abd")), (same_text, ("h\u00e9\u20ac\U1f600", "x")),
      (same_text, ("\xc3", "\xa9")), (same_text, ("a\xe2\x82", "")), (same_text, ("\xf0\x9f\xff\x80\xc0\x80\x80", "")),
      (same_text, ("\xf8\x80\xed\xa0\x80\xf4\x90\x80\x80\x80", "")), (greet, ("\xc3", "\xa9")), (fsum, ([0.1, 0.2, 0.3],)), (fsum, (Float64[],)))
for f in (tuple_kind, tuple_isa, nested_isa, single_isa, single_egal, single_assert, tuple_assert), b in (true, false)
    push!(CASES, (f, (b,)))
end
for i in (-2, -1, 0, 1, 2, 3, 9)
    push!(CASES, (caught_value, (Int64[5, 6], i)), (caught_callee, (i,)), (caught_nested, (i,)),
          (caught_unused, (Int64[5, 6], i)))
end
push!(CASES, (stale_exception, (0,)), (empty_tuple, (((), 3), true)),
      (empty_tuple, (((), 3), false)), (loop_exception, (0,)), (loop_exception, (1,)))
push!(CASES, (effect_before_throw, (Int64[10, 20],)), (effect_before_throw, (Int64[],)),
      (field_before_throw, (1,)), (field_before_throw, (-2,)), (inbounds_read, (Int64[4, 5], 2)))
let bytes = UInt8[0x00, 0x41, 0x7f, 0x80, 0xbf, 0xc0, 0xc2, 0xdf, 0xe0, 0xed, 0xef, 0xf0, 0xf4, 0xf7, 0xf8, 0xff]
    for a in bytes, b in bytes
        push!(CASES, (same_text, (String([a, b]), "")))
    end
    state = UInt64(12345)
    for _ in 1:400
        text = UInt8[]
        for _ in 1:(state >> 60)
            state = state * 6364136223846793005 + 1442695040888963407
            push!(text, (state >> 33) % 3 == 0 ? UInt8((state >> 40) % 256) : bytes[(state >> 40) % 16 + 1])
        end
        state = state * 6364136223846793005 + 1442695040888963407
        push!(CASES, (same_text, (String(text), "")))
    end
end
for a in F, b in F
    push!(CASES, (fmul, (a, b)), (fdiv, (a, b)), (fcmp, (a, b)))
end
for a in F
    push!(CASES, (fmisc, (a,)), (froot, (a,)))
end

kind(x::Int64) = 1
kind(x::Bool) = 2
kind(x::Nothing) = 3
kind(x::BigInt) = 4
classify(x::Union{Int64,Bool,Nothing,BigInt}) = kind(x) * 10
pick(flag::Bool, n::Int64) = flag ? n : big(n)
after_pick(flag::Bool, n::Int64) = pick(flag, n) + 1
function accumulate(n::Int64)
    total = 0
    add = x -> (total += x)
    for i in 1:n
        add(i)
    end
    return total
end
function counter(n::Int64)
    calls = 0
    bump() = (calls += 1; calls)
    bump()
    bump()
    return calls + n
end
for a in Int64[-4, 0, 5]
    push!(CASES, (classify, (a,)), (after_pick, (true, a)), (after_pick, (false, a)),
          (accumulate, (a,)), (counter, (a,)))
end
push!(CASES, (classify, (true,)), (classify, (nothing,)), (classify, (big(3),)))

hits::Int64 = 0
loose = 5
function hit(n::Int64)
    global hits
    hits += n
    return hits + loose
end
set_loose(n::Int64) = (global loose = n; nothing)
read_both() = (hits, loose)
push!(CASES, (hit, (3,)), (hit, (4,)), (read_both, ()), (set_loose, (10,)), (hit, (1,)),
      (read_both, ()))

struct Splat
    a
    b
    Splat(t::Tuple{Int64,Int64}) = new(t...)
end
mutable struct SplatCell
    a
    b
    SplatCell(t::Tuple{Int64,Int64}) = new(t...)
end
splatted(a::Int64, b::Int64) = Splat((a, b))
splatted_cell(a::Int64, b::Int64) = (c = SplatCell((a, b)); c.a = b; c)
function one_to(n::Int64)
    s = 0
    for i in Base.OneTo(n)
        s += i
    end
    return (s, length(Base.OneTo(n)))
end
strict_or(a::Int64, b::Int64) = (a < 0) | (b < 0)
for a in Int64[-3, 0, 4], b in Int64[-1, 7]
    push!(CASES, (splatted, (a, b)), (splatted_cell, (a, b)), (strict_or, (a, b)))
end
push!(CASES, (one_to, (0,)), (one_to, (-5,)), (one_to, (4,)))

mutable struct OrderedFields
    const id::Int64
    @atomic counter::Int64
    value::Int64
end

function read_fields(r::OrderedFields, bounds::Bool)
    return (getfield(r, :id, :not_atomic), getfield(r, 2, :monotonic),
            getfield(r, :counter, :acquire, bounds), getfield(r, 3, bounds))
end

push!(CASES, (read_fields, (OrderedFields(1, 2, 3), true)), (read_fields, (OrderedFields(3, 2, 1), false)))

@inline function checked_byte(x::Int64)
    @boundscheck Int8(x)
    return x
end

function accepts_byte(x::Int64)
    try
        checked_byte(x)
        return true
    catch
        return false
    end
end

@inline function checked_widen(x::Int8)
    @boundscheck Int64(x)
    return x
end

unchecked_widen(x::Int8) = @inbounds checked_widen(x)

for x in (-129, -128, 127, 128)
    push!(CASES, (accepts_byte, (x,)))
end
push!(CASES, (unchecked_widen, (typemin(Int8),)), (unchecked_widen, (typemax(Int8),)))

mutable struct ByteReading
    value::Int8
end

function set_reading!(r::ByteReading, x::Int64)
    try
        r.value = Int8(x)
        return true
    catch
        return false
    end
end

for x in (127, 128, -129)
    push!(CASES, (set_reading!, (ByteReading(Int8(7)), x)))
end
