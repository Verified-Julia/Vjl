# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

import Base: decompose
using VJL.Spec

@spec function fact_spec(n::BigInt)
    @decreases n
    return n <= 0 ? big(1) : n * fact_spec(n - 1)
end

@spec function trim(p::Vector{BigInt})
    @decreases length(p)
    return isempty(p) || p[end] != 0 ? p : trim(p[1:end-1])
end

@spec function find_from(v::Vector{Int64}, x::Int64, k::Int64)
    @decreases length(v) - k
    return k < length(v) ? (v[k+1] == x || find_from(v, x, k + 1)) : false
end

@spec function find_and(v::Vector{Int64}, x::Int64, k::Int64)
    @decreases length(v) - k
    return k < length(v) && (v[k+1] == x || find_and(v, x, k + 1))
end

@spec covered(v::Vector{Int64}, first::Int64) =
    all(x -> any(y -> find_from(v, x, y), v), max(first,-2):2)

@spec admissible_count(v::Vector{Int64}, first::Int64, limit::Int64) =
    first < limit && length(v) <= limit &&
    all(k -> find_from(v, k, max(first, -1)), v) &&
    sum((covered(v, k) ? 1 : 0) for k in v) <= limit

@spec sorted(v::Vector{Int64}) = all(i -> v[i] <= v[i+1], 1:length(v)-1)

@spec middle(v::Vector{Int64}) = v[length(v) ÷ 2 + 1]

@spec positive(x::Int64) = x > 0

@spec function positive_head(v::Vector{Int64})
    head_value = v[1]
    return head_value > 0 && all(entry -> entry >= head_value, v)
end

@spec sorted_middle(v::Vector{Int64}) = sorted(v) && middle(v) >= v[1]

@spec machine_integer(x::Int64) = x == x
@spec machine_integer(x::BigInt) = x != x

@spec function early_choice(x::Int64)
    a = x > 0 ? (return false) : true
    return a || true
end

@spec function tail_choice(x::Int64)
    if x > 0
        return true
    else
        return x == 0
    end
end

@spec function bucket(x::Int64, y::Int64)
    if x < 0
        return 11
    elseif x == 0
        return 13
    elseif 12 ÷ y > 0
        return 17
    else
        return 19
    end
end

@spec function branch_guard(x::Int64, y::Int64)
    if x < 0
        return true
    elseif y == 0
        return false
    elseif 6 ÷ x == y
        return true
    else
        return false
    end
end

@spec function count_steps(x::Int64)
    @decreases x
    if x <= 0
        return 0
    elseif x == 1
        return 1
    else
        return 1 + count_steps(x - 1)
    end
end

@spec function early_elseif(x::Int64)
    selected = if x < 0
        true
    elseif x == 0
        return true
    else
        false
    end
    return !selected
end

@spec(same_line_choice(x::Int64) = x > 0); @spec(same_line_choice(x::Int64) = x < 0)
@spec(replaced_choice(x::Int64) = x > 0); replaced_choice(x::Int64) = x < 0

@spec indexed_value(v::Vector{Int64}, i::Int64) = v[i]
@spec indexed_sign(v::Vector{Int64}, i::Int64) = indexed_value(v, i) > 0 ? 1 : 0

@spec literal_parts(x::Int64) = div(x, 8) + mod(x, 8) + (x >> 3) + 2^5
@spec guarded_entry(v::Vector{Int64}, i::Int64) = 1 <= i <= length(v) ? v[i] : 0
@spec guarded_zero(v::Vector{Int64}, i::Int64) = i >= 1 && i <= length(v) && v[i] == 0
@spec half_guarded(v::Vector{Int64}, i::Int64) = i >= 1 ? v[i] : 0

@spec wide_part(v::Vector{Int64}, i::Int64, k::Int64) = v[i] - k
@spec wide_sum(v::Vector{Int64}, i::Int64) =
    wide_part(v, i, 0) +
    wide_part(v, i, 1) +
    wide_part(v, i, 2) +
    wide_part(v, i, 3) +
    wide_part(v, i, 4) +
    wide_part(v, i, 5) +
    wide_part(v, i, 6) +
    wide_part(v, i, 7) +
    wide_part(v, i, 8) +
    wide_part(v, i, 9) +
    wide_part(v, i, 10) +
    wide_part(v, i, 11) +
    wide_part(v, i, 12) +
    wide_part(v, i, 13) +
    wide_part(v, i, 14) +
    wide_part(v, i, 15) +
    wide_part(v, i, 16) +
    wide_part(v, i, 17) +
    wide_part(v, i, 18) +
    wide_part(v, i, 19) +
    wide_part(v, i, 20) +
    wide_part(v, i, 21) +
    wide_part(v, i, 22) +
    wide_part(v, i, 23) +
    wide_part(v, i, 24) +
    wide_part(v, i, 25) +
    wide_part(v, i, 26) +
    wide_part(v, i, 27) +
    wide_part(v, i, 28) +
    wide_part(v, i, 29) +
    wide_part(v, i, 30) +
    wide_part(v, i, 31) +
    wide_part(v, i, 32) +
    wide_part(v, i, 33) +
    wide_part(v, i, 34) +
    wide_part(v, i, 35) +
    wide_part(v, i, 36) +
    wide_part(v, i, 37) +
    wide_part(v, i, 38) +
    wide_part(v, i, 39)
@spec wide_large(v::Vector{Int64}, i::Int64) =
    wide_part(v, i, 0) > 1 &&
    wide_part(v, i, 1) > 0 &&
    wide_part(v, i, 2) > -1 &&
    wide_part(v, i, 3) > -2 &&
    wide_part(v, i, 4) > -3 &&
    wide_part(v, i, 5) > -4 &&
    wide_part(v, i, 6) > -5 &&
    wide_part(v, i, 7) > -6 &&
    wide_part(v, i, 8) > -7 &&
    wide_part(v, i, 9) > -8 &&
    wide_part(v, i, 10) > -9 &&
    wide_part(v, i, 11) > -10 &&
    wide_part(v, i, 12) > -11 &&
    wide_part(v, i, 13) > -12 &&
    wide_part(v, i, 14) > -13 &&
    wide_part(v, i, 15) > -14 &&
    wide_part(v, i, 16) > -15 &&
    wide_part(v, i, 17) > -16 &&
    wide_part(v, i, 18) > -17 &&
    wide_part(v, i, 19) > -18 &&
    wide_part(v, i, 20) > -19 &&
    wide_part(v, i, 21) > -20 &&
    wide_part(v, i, 22) > -21 &&
    wide_part(v, i, 23) > -22 &&
    wide_part(v, i, 24) > -23 &&
    wide_part(v, i, 25) > -24 &&
    wide_part(v, i, 26) > -25 &&
    wide_part(v, i, 27) > -26 &&
    wide_part(v, i, 28) > -27 &&
    wide_part(v, i, 29) > -28 &&
    wide_part(v, i, 30) > -29 &&
    wide_part(v, i, 31) > -30 &&
    wide_part(v, i, 32) > -31 &&
    wide_part(v, i, 33) > -32 &&
    wide_part(v, i, 34) > -33 &&
    wide_part(v, i, 35) > -34 &&
    wide_part(v, i, 36) > -35 &&
    wide_part(v, i, 37) > -36 &&
    wide_part(v, i, 38) > -37 &&
    wide_part(v, i, 39) > -38
@spec wide_choice(v::Vector{Int64}, i::Int64) =
    i == 0 ? wide_part(v, i, 0) > 2 :
    i == 1 ? wide_part(v, i, 1) > 1 :
    i == 2 ? wide_part(v, i, 2) > 0 :
    i == 3 ? wide_part(v, i, 3) > -1 :
    i == 4 ? wide_part(v, i, 4) > -2 :
    i == 5 ? wide_part(v, i, 5) > -3 :
    i == 6 ? wide_part(v, i, 6) > -4 :
    i == 7 ? wide_part(v, i, 7) > -5 :
    i == 8 ? wide_part(v, i, 8) > -6 :
    i == 9 ? wide_part(v, i, 9) > -7 :
    i == 10 ? wide_part(v, i, 10) > -8 :
    i == 11 ? wide_part(v, i, 11) > -9 :
    i == 12 ? wide_part(v, i, 12) > -10 :
    i == 13 ? wide_part(v, i, 13) > -11 :
    i == 14 ? wide_part(v, i, 14) > -12 :
    i == 15 ? wide_part(v, i, 15) > -13 :
    i == 16 ? wide_part(v, i, 16) > -14 :
    i == 17 ? wide_part(v, i, 17) > -15 :
    i == 18 ? wide_part(v, i, 18) > -16 :
    i == 19 ? wide_part(v, i, 19) > -17 :
    i == 20 ? wide_part(v, i, 20) > -18 :
    i == 21 ? wide_part(v, i, 21) > -19 :
    i == 22 ? wide_part(v, i, 22) > -20 :
    i == 23 ? wide_part(v, i, 23) > -21 :
    i == 24 ? wide_part(v, i, 24) > -22 :
    i == 25 ? wide_part(v, i, 25) > -23 :
    i == 26 ? wide_part(v, i, 26) > -24 :
    i == 27 ? wide_part(v, i, 27) > -25 :
    i == 28 ? wide_part(v, i, 28) > -26 :
    i == 29 ? wide_part(v, i, 29) > -27 :
    i == 30 ? wide_part(v, i, 30) > -28 :
    i == 31 ? wide_part(v, i, 31) > -29 :
    i == 32 ? wide_part(v, i, 32) > -30 :
    i == 33 ? wide_part(v, i, 33) > -31 :
    i == 34 ? wide_part(v, i, 34) > -32 :
    i == 35 ? wide_part(v, i, 35) > -33 :
    i == 36 ? wide_part(v, i, 36) > -34 :
    i == 37 ? wide_part(v, i, 37) > -35 :
    i == 38 ? wide_part(v, i, 38) > -36 :
    wide_part(v, i, 39) > -37

@spec byte_at(b::Vector{UInt8}, i::Int64) = 1 <= i <= length(b) ? Int64(b[i]) : -1
@spec byte_succ(b::Vector{UInt8}, i::Int64) = 1 <= i <= length(b) ? Int16(b[i] + 1) : Int16(-1)
@spec byte_total(b::Vector{UInt8}) = sum(Int64(e) for e in b)
@spec widened(b::Vector{UInt8}) = [Int64[]; b]
@spec function byte_fold(b::Vector{UInt8}, k::Int64)
    @decreases length(b) - k
    return k >= length(b) || k < 0 ? 0 : Int64(b[k+1]) + 2 * byte_fold(b, k + 1)
end
@spec twice(c::UInt8) = Int64(c) * 2
@spec sum_twice(c::UInt8, d::UInt8) = twice(c + d)
@spec signed_bit(x::Int64, j::Int64) = 0 <= j < 64 ? (x >> j) & 1 : -1
@spec guarded_shift(x::UInt64, j::Int64) = j < 0 ? 0x0000000000000000 : x << j
@spec guarded_div(x::Int64, y::Int64) = y == 0 ? 0 : div(x, y)
@spec guarded_fld(x::Int64, y::Int64) = y > 0 && fld(x, y) > 0
@spec low_byte(x::Int64) = UInt8(mod(x, 256))
@spec small(x::Int64) = 0 <= x <= 127 ? Int8(x) : Int8(0)
@spec masked_int8(x::UInt64) = Int8(x & 0x000000000000007f)
@spec power_guard(k::Int64) = k >= 0 && k < 62 ? 2^k : 0
@spec unguarded_shift(x::UInt64, j::Int64) = x << j

@spec next_byte(d::Vector{UInt8}, i::Int64) = 1 <= i < length(d) ? Int64(d[i + 1]) : 0
@spec chained_byte(d::Vector{UInt8}, k::Int64, n::Int64) = 1 <= k < n && n <= length(d) ? Int64(d[k]) : 0
@spec head_byte(d::Vector{UInt8}) = isempty(d) ? 0 : Int64(d[1])
@spec gap_quotient(x::Int64, y::Int64) = y < x ? div(1, big(x) - y) : big(0)
@spec offset_byte(x::Int64, lo::Int64) = lo <= x <= lo + 255 ? Int64(UInt8(x - lo)) : 0
@spec window_bits(d::Vector{UInt8}, p::Int64, n::Int64, m::Int64) = n <= m && m <= 63 ? lsb_bits(d, p, n) : 0
@spec last_entry(p::Vector{Int64}) = isempty(p) ? 0 : p[end]
@spec first_pair(g::Vector{Int64}) = length(g) >= 2 && g[1] <= g[2]
@spec power_residue(s::BigInt, e::Int8) = e <= 0 ? mod(s, big(2)^(-e)) : s
@spec twice_read(v::Vector{Int64}, i::Int64) = v[i] + v[i]
@spec loose_next(d::Vector{UInt8}, i::Int64) = i <= length(d) ? Int64(d[i + 1]) : 0

@spec function dom_byte(d::Vector{UInt8}, i::Int64)
    @requires 1 <= i <= length(d)
    Int64(d[i])
end

@spec function dom_even(x::Int64)
    @requires x >= 0
    iseven(x)
end

@spec function dom_steps(n::Int64)
    @requires n >= 0
    @decreases n
    n == 0 ? 0 : dom_steps(n - 1) + 1
end

@spec function dom_nested(d::Vector{UInt8}, i::Int64)
    @requires d[i] > 0
    Int64(d[i]) - 1
end

@spec dom_all(d::Vector{UInt8}) = all(i -> dom_byte(d, i) < 256, 1:length(d))
@spec dom_some(d::Vector{UInt8}) = all(i -> dom_byte(d, i) < 256, 0:length(d))
@spec dom_guarded(d::Vector{UInt8}, i::Int64) = 1 <= i <= length(d) ? dom_byte(d, i) : 0
@spec dom_twice(d::Vector{UInt8}, i::Int64) = dom_byte(d, i) + dom_byte(d, i)

@spec else_scan(v::Vector{Int64}, i::Int64, n::Int64) =
    i >= 1 ? (v[i] == 0 ? 1 : (all(k -> v[i] > k, 1:n) ? 2 : 3)) : 0

@spec raised(a::Int64, p::Int64) = mod(big(a)^(p - 2), p)
@spec eliminated(v::Vector{Int64}, w::Vector{Int64}, p::Int64) =
    [mod(v[k] - v[end] * raised(w[end], p) * (k > length(v) - length(w) ? w[k-(length(v)-length(w))] : 0), p) for k in 1:length(v)-1]

@spec low_nibble(x::Int64) = Int8(bits(x, 0, 4))
@spec rev_byte(x::Int64) = UInt8(reverse_bits(x, 8))

struct Pt
    x::Int64
    y::Int64
end

struct Byte1
    v::UInt8
end

struct Boxed{T}
    value::T
end

@spec t1(b::Boxed{UInt8}) = Int64(b.value)
@spec t2(m::Vector{Vector{UInt8}}, i::Int64, j::Int64) =
    1 <= i <= length(m) && 1 <= j <= length(m[i]) ? Int64(m[i][j]) : 0
@spec t3(ps::Vector{Pt}, i::Int64) = 1 <= i <= length(ps) ? ps[i].x >> 1 : 0
@spec t4(m::Vector{Vector{UInt8}}, i::Int64) = 1 <= i <= length(m) ? t5(m[i]) : 0
@spec t5(d::Vector{UInt8}) = sum(Int64(e) for e in d)
@spec t6(ps::Vector{Pt}) = all(p -> Int16(p.y) == p.y || p.y > 0, ps)
@spec t7(b::Boxed{UInt8}) = t8(Byte1(b.value))
@spec t8(c::Byte1) = Int64(c.v)
@spec top_bits(d::Vector{UInt8}) = msb_bits(d, 0, 2)
@spec largest(v::Vector{Int64}) = length(v) >= 1 ? maximum(v) : 0
@spec first_zero(v::Vector{Int64}) = something(findfirst(k -> v[k] == 0, 1:length(v)), 0)
@spec dict_total(h::Dict{Int16,Int32}) = get(h, Int16(1), Int32(0)) + get(h, Int16(5), Int32(0))

const TOTAL_SPECS = [:next_byte, :chained_byte, :head_byte, :gap_quotient, :offset_byte, :window_bits, :last_entry,
                     :first_pair, :power_residue, :sorted, :trim, :dom_all, :dom_guarded, :low_nibble, :rev_byte,
                     :t1, :t2, :t3, :t4, :t5, :t7, :t8, :top_bits, :largest, :first_zero, :dict_total]
const PARTIAL_SPECS = [:loose_next, :twice_read, :dom_byte, :dom_even, :dom_steps, :dom_nested, :dom_some, :dom_twice, :else_scan,
                       :raised, :eliminated]

struct Window
    pos::Int64
    count::Int64
end

@spec window(x::Int64, y::Int64) = Window(x, y)
@spec unboxed(w::Boxed{Int64}) = w.value
@spec window_end(w::Window) = w.pos + w.count
@spec ordered(x::Int64, y::Int64) = (low = min(x, y), high = max(x, y))

const type_choices = [Int64, BigInt]
chosen_type(x::BigInt) = false
@spec chosen_type(x::popfirst!(type_choices)) = x == 1

module Shadow
using VJL: VjlReal
gamma(x) = x
min(x, y) = x
(<=)(x, y) = false
end

module Overloads
struct Entry
    n::Int64
end
Base.length(v::Vector{Entry}) = 10
Base.getindex(v::Vector{Entry}, i::Int) = Entry(10)
Base.vcat(v::Vector{Entry}, w::Vector{Entry}) = 10
Base.vect(a::Entry, b::Entry) = 10
Base.getindex(::Type{Entry}, e::Entry) = 10
Base.:(!=)(a::Entry, b::Entry) = true
Base.fld(::UInt16, ::UInt16) = UInt16(3)
end

const REJECTED_EXPRS = [
    (@__MODULE__, :(early_choice(1)), "a return before the end"),
    (@__MODULE__, :(early_elseif(0)), "a return before the end"),
    (@__MODULE__, :(if true; 1; elseif false; 2; else; true; end == 1), "have types"),
    (@__MODULE__, :(if true; true; elseif false; false; end), "needs an else branch"),
    (@__MODULE__, :(if true; true; elseif begin push!(Int64[], 1); true end; true; else; false; end),
     "only assignments may precede"),
    (@__MODULE__, :(replaced_choice(1)), "not a @spec function"),
    (@__MODULE__, :(chosen_type(big(1))), "not a @spec function"),
    (@__MODULE__, :(all(i > 1 for i in 1:2, j in 1:0)), "single iterator"),
    (@__MODULE__, :(any(i > 1 for i in 1:2, j in 1:0)), "single iterator"),
    (@__MODULE__, :(sum(i for i in 1:2, j in 1:3) == 3), "single iterator"),
    (@__MODULE__, :(length([i for i in 1:2, j in 1:3]) == 2), "single iterator"),
    (@__MODULE__, :(+("abc") == "abc"), "+ on String"),
    (@__MODULE__, :(iszero(1, 2)), "in a contract"),
    (@__MODULE__, :(1 ≈ 2 < 3), "comparison chain"),
    (Shadow, :(abs(min(3, 5)) == 3), "another meaning"),
    (Shadow, :(1 <= 2 <= 3), "another meaning"),
    (Shadow, :(gamma(VjlReal(1)) == 1), "gives gamma another meaning"),
    (Overloads, :(fld(0x0001, 0x0002) == 3), "redefines"),
    (@__MODULE__, :(any(Int8 -> typemin(Int8) == 0, 0:1)), "constant type name"),
    (Overloads, :(length(Entry[]) == 0), "redefines"),
    (Overloads, :(isempty(Entry[])), "redefines"),
    (Overloads, :(first(Entry[]).n == 10), "redefines"),
    (Overloads, :(all(e -> e.n > 0, Entry[])), "redefines"),
    (Overloads, :(Entry[][1].n == 10), "redefines"),
    (Overloads, :(isempty([Entry[]; Entry[]])), "redefines"),
    (Overloads, :(isempty([Entry(1), Entry(1)])), "redefines"),
    (Overloads, :(isempty(Entry[Entry(1)])), "redefines"),
    (Overloads, :(Entry(1) != Entry(1)), "redefines"),
    (@__MODULE__, :(Stack(Int64[1], 2) == Stack(Int64[1], 2)), "does not decide by comparing contents"),
    (@__MODULE__, :(Int64[10, 20, 30][Int64[end, 1][1]] == 30), "`end` inside a typed vector literal"),
    (@__MODULE__, :(bit(1.0, 2) == 0), "bit takes two integers"),
    (@__MODULE__, :(lsb_bits(Int64[1], 0, 8) == 1), "lsb_bits takes a Vector{UInt8}"),
    (@__MODULE__, :(slice(1, 2, 3) == 1), "slice takes a vector"),
    (@__MODULE__, :(count(1:3) == 3), "count: write"),
    (@__MODULE__, :((a = 1, a = 2).a == 1), "a named tuple with a repeated field"),
]

struct Point
    x::Int64
    y::Int64
end

struct Stack
    items::Vector{Int64}
    limit::Int64
end

struct Nest
    inner::Stack
    rows::Vector{Vector{Int64}}
end

@spec within(s::Stack) = length(s.items) <= s.limit
@spec head_row(u::Nest) = u.rows[1]

const S = [Stack(Int64[], 0), Stack(Int64[3], 1), Stack(Int64[1, 2, 3], 2), Stack(Int64[5, 0, -5], 5)]
const TV = [(true, Int64[]), (false, Int64[2, 2]), (true, Int64[7]), (false, Int64[1, 2])]
const U = [Nest(Stack(Int64[], 0), Vector{Int64}[]), Nest(Stack(Int64[4], 1), [Int64[4, 1], Int64[]]),
           Nest(Stack(Int64[1, 2], 3), [Int64[]]), Nest(Stack(Int64[2], 2), [Int64[2], Int64[2, 2, 2]])]

const K5 = 5
const FLAG = false
const I = Int64[0, 1, -1, 7, -7, typemax(Int64), typemin(Int64)]
const B = [UInt8[], UInt8[0x00], UInt8[0x01, 0xff, 0x80], UInt8[0x12, 0x34]]
const C = UInt8[0x00, 0x01, 0x7f, 0x80, 0xff]
const W = [Boxed{Int64}(0), Boxed{Int64}(7), Boxed{Int64}(-7)]
const V = [Int64[], Int64[3], Int64[1, 2, 3], Int64[5, 0, -5], Int64[2, 2], [typemax(Int64), 1]]
const Q = [Boxed{UInt8}(0x00), Boxed{UInt8}(0x07), Boxed{UInt8}(0xff)]
const M = [Vector{UInt8}[], [UInt8[0x01], UInt8[]], [UInt8[0x02, 0x03], UInt8[0xff]]]
const P = [Pt[], [Pt(2, 3)], [Pt(-5, 40000), Pt(typemin(Int64), -1)]]
const H = [Dict{Int16,Int32}(), Dict{Int16,Int32}(1 => 10), Dict{Int16,Int32}(-3 => 0, 5 => -7, 100 => typemax(Int32))]
const EXPRS = Any[
    :(size(A, x) == 1), :(length(A) == size(A, 1) * size(A, 2)),
    :(A[x, 1] > 0), :(size(A, 2) < 3 || A[2, 3] == 6),
    :(same_line_choice(x)), :(tail_choice(x)), :(chosen_type(1)), :(positive_head(v)), :(!positive_head(v)),
    :(indexed_sign(v, length(v)) == 1),
    :(literal_parts(x) == 32), :(guarded_entry(v, x) == 0), :(guarded_zero(v, x)), :(half_guarded(v, x) == 0),
    :(bucket(x, y) == 17), :(branch_guard(x, y)), :(count_steps(x % 6) == max(x % 6, 0)),
    :(if x < 0
        true
    elseif x == y
        false
    elseif 1 ÷ y > 0
        if x == 0
            false
        elseif y > 0
            true
        else
            false
        end
    else
        x == 0
    end),
    :((if x == 0
        11
    elseif 12 ÷ y > 0
        13
    elseif y < 0
        1 ÷ x
    else
        17
    end) == 13),
    :(all(y -> begin
        return y >= 0
    end, v)),
    :(x + y == y + x), :(x * y > x), :(x - y < 0), :(x ÷ y == 0), :(x % y >= 0), :(mod(x, y) >= 0),
    :(fld(x, y) <= div(x, y)), :(-x == x), :(abs(x) >= 0), :(min(x, y) <= max(x, y)), :(x^2 >= 0),
    :(min(x, UInt64(5)) == 5), :(max(UInt64(5), x) == x), :(max(x, UInt8(7)) >= 7), :(v[A[size(A, 1), 1]] > 0),
    :(x < y <= 2x), :(x != y || x == 0), :(!(x > 0) && y > 0), :(x > 0 ? y ÷ x > 0 : y > 0),
    :(big(x) * y == x * big(y)), :(Int8(x) == x), :(x == typemax(Int64)), :(x in 1:10), :(x ∉ -1:1),
    :(iseven(x) || isodd(y)), :(iszero(x * y)),
    :(length(v) > 0 && v[1] == x), :(v[1] == x), :(isempty(v) || first(v) <= last(v)),
    :(all(k -> v[k] != x, 1:length(v))), :(find_from(v, x, 0)), :(find_and(v, x, 0)), :(!find_and(v, x, 1)), :(any(k -> v[k] == x, eachindex(v))), :(all(e -> e >= 0, v)),
    :(any(e -> e == y, v)), :(all(k -> v[k] < v[k+1], 1:length(v))), :(any(k -> v[k+1] == x, 1:length(v))),
    :((x == y) == any(e -> e < 0, v)), :(all(e -> e >= 0, v) == (x == y)),
    :(!all(k -> v[k] == 0, 1:length(v))), :(sum(v) == x), :(sum(v[k] for k in 1:length(v)) > 0),
    :(x in v), :(v[2:end] == v[1:end-1]), :(v == [v[1]; v[2:end]]), :(length([e * 2 for e in v]) == length(v)),
    :(sorted(v)), :(covered(v, x)), :(!covered(v, x)), :(admissible_count(v, x, y)), :(!admissible_count(v, x, y)),
    :(middle(v) >= x), :(length(trim([big(e) for e in v])) <= length(v)),
    :(fact_spec(big(x % 12)) > x % 12), :(Point(x, y) == Point(y, x)), :(Point(x, y).x == x),
    :((x, y)[1] == x), :(typemin(Int64) < x),
    :(x + 1 > x), :(2x == x + x), :(x * x >= 0), :(-x != x || x == 0), :(abs(x) == abs(-x)),
    :(x - y + y == x), :(big(x) + 1 > x), :(Int8(x % 100) * Int8(2) == 2 * Int8(x % 100)),
    :(sum(v) >= x), :(sum(v[k] * 2 for k in 1:length(v)) == 2 * sum(v)), :(x^3 == x * x * x),
    :(!sorted(v)), :(sorted(v) == positive(x)), :(positive(x) || sorted(v)), :(!positive(x)), :(sorted_middle(v)),
    :(x & y == y & x), :(x & 255 >= 0), :((x | y) & x == x), :(x ⊻ x == 0), :(xor(x, y) == (x | y) - (x & y)),
    :(~x == -x - 1), :(x << 1 == x * 2 || x > 2^62 || x < -2^62), :(y < 0 || x << (y % 70) == 0),
    :(y < 0 || x >> (y % 70) <= abs(x)), :(y < 0 || x >>> (y % 70) >= 0 || y % 70 == 0), :(x >> 1 == fld(x, 2)),
    :((x > 0) & (x < 5)), :((x > 0) | (x < -3)), :((x > 0) ⊻ (x > 3)), :(Point(x + y, y).x == x + y),
    :(Int64[x + y][1] == x + y), :(length("héllo") == x), :(x < K5), :(FLAG || x > 0),
    :(!sorted_middle(v) || x > 0), :(any(k -> positive(v[k]), 1:length(v))), :(middle(v) == middle(v[1:end])),
    :(1 ^ (1-2) == 1), :((-1)^(-1) == -1), :(true || (-1)^(-1) == -1),
    :(machine_integer(2^63) == machine_integer(typemax(Int64) + 1)),
    :(length([Int8(-1), UInt8(0)]) == 2), :([Int8(1), UInt8(0)] == UInt8[1, 0]),
    :(length([Int8[-1]; UInt8[0]]) == 2), :(length([UInt8[0]; Int8(-1)]) == 2),
    :([Int8[1]; UInt8(0)] == UInt8[1, 0]), :(0 in Int8(-1):UInt8(1)),
    :(0 in Int8(0):UInt8(1)), :(all(i -> i >= 0, Int8(-1):UInt8(1))),
    :(isempty(v[UInt8(1):Int8(-1)])),
    :(typemin(Base.Int8) == -128), :(all(nothing -> nothing == 1, 0:1)),
    :(typemin(Int128) == -big(2)^127), :(typemax(UInt128) == big(2)^128 - 1),
    :(big(2)^1024 - big(2)^970 == big(2)^970 * (big(2)^54 - 1)), :(2^53 > 2^52 + 1),
    :(machine_integer(2^63)), :(machine_integer(x + 1)), :(machine_integer(big(x) + 1)),
    :(any(i -> 3 ÷ i > 0, [1, 0])), :(any(i -> 3 ÷ i > 0, [0, 1])),
    :(all(i -> 3 ÷ i > 0, [-1, 0])), :(all(i -> 3 ÷ i > 0, [0, -1])),
    :((x == 0) == any(i -> 3 ÷ i > 0, [1, 0])), :((x == 0) == any(i -> 3 ÷ i > 0, [0, 1])),
    :(any(i -> all(i -> 4 ÷ i > 0, [i, 0]), [1, -1])),
    :(all(i -> any(j -> j == i || 2 ÷ j > 0, [i, 0]), [-1, 0])),
    :(all(i -> [x, y][i] == [x, y][i], eachindex([x, y]))),
    :(all(i -> [x][i] == 0, 1:length(v))),
    :(z == z), :(z != z), :(isequal(z, -0.0)), :(isfinite(z)), :(isnan(z)),
    :(!(z < -0.0)), :(z <= 0.0), :(z > 0.0), :(z >= 0.0),
    :(sqrt(z) >= 0.0), :(z < 0.0 || sqrt(z) >= 0.0),
    :(isequal(abs(-z), abs(z))), :(isequal(+z, z)), :(isequal(z / 0.0, Inf)), :(z + 0x1.0p-53 == z),
    :(isfinite(z - z)), :(z * z == 1.0), :(Float64(x) >= 0.0),
    :(decompose(z)[1] > 0), :(decompose(z)[2] <= 0), :(decompose(z)[3] == -1),
    :(length(s.items) <= s.limit), :(all(e -> e > 0, s.items)), :(s.items[1] == s.limit),
    :(isempty(t[2]) || t[2][1] > 0), :(t[1] && t[2][end] == 7), :(sum(s.items) == s.limit + length(t[2])),
    :(s.items == t[2]), :((s.items, s.limit) == (t[2], 1)), :(within(s)), :(!within(s) || s.limit >= 0),
    :(any(k -> s.items[k] == x, 1:length(s.items))), :(x in s.items), :(s.items[2:end] == t[2][1:end-1]),
    :(head_row(u) == u.inner.items), :(all(r -> length(r) <= u.inner.limit, u.rows)),
    :(u.rows[end][1] == u.inner.items[1]), :(Stack(s.items, 0).items == s.items), :(positive_head(t[2])),
    :(within(u.inner) == (length(u.inner.items) <= u.inner.limit)), :(all(i -> u.rows[i][i] > 0, eachindex(u.rows))),
    :(wide_sum(v, x) > 100), :(wide_large(v, x)), :(!wide_large(v, x)), :(wide_choice(v, x)),
    :(byte_at(b, x) == 1), :(Int8(byte_at(b, x)) == 1), :(byte_succ(b, x) > 1), :(byte_total(b) == x),
    :(widened(b) == [Int64(e) for e in b]), :(widened(b) == v), :(byte_fold(b, 0) == x), :(Int8(byte_fold(b, 0)) > 0),
    :(sum_twice(c, c) > 255), :(twice(c) == x), :(signed_bit(x, y) == 1), :(guarded_shift(UInt64(c), y) == 0),
    :(guarded_div(x, y) == 0), :(guarded_fld(x, y)), :(low_byte(x) == 0x07), :(small(x) == 7),
    :(masked_int8(UInt64(c)) == 127), :(power_guard(y) > 1), :(unguarded_shift(UInt64(c), y) == 0),
    :(window(x, y).pos == x), :(window_end(window(x, y)) > 0), :(Int8(window(x, y).count) == 7),
    :(ordered(x, y).low <= ordered(x, y).high), :(ordered(x, y).high == x), :((lo = x, hi = y).hi == y),
    :(bit(x, y) == 1), :(bit(c, 7) == 1), :(lsb_bits(b, x, 8) == 255), :(lsb_bits(b, 0, y) >= 0),
    :(lsb_bits(b, 4, 8) == 0x1f), :(slice(v, x, y) == v), :(length(slice(b, 2, x)) == 1),
    :(count(k -> v[k] > 0, 1:length(v)) == 2), :(count(e -> e > 0, v) == x), :(count(k -> 6 ÷ k > 1, -1:1) == 2),
    :(count(6 ÷ k > 1 for k in 1:3) == 3), :(w.value == 7), :(unboxed(w) > 0), :(div(7, w.value) == 1),
    :(next_byte(b, x) == 1), :(chained_byte(b, x, y) > 0), :(head_byte(b) == 18), :(gap_quotient(x, y) == 0),
    :(offset_byte(x, y) == 7), :(window_bits(b, 0, x, y) == 1), :(last_entry(v) == x), :(first_pair(v)),
    :(!first_pair(v)), :(power_residue(big(x), Int8(y % 100)) == 0), :(twice_read(v, x) == 4), :(loose_next(b, x) == 0),
    :(dom_byte(b, x) == 18), :(dom_even(x)), :(dom_steps(x % 7) == 3), :(dom_nested(b, x) == 17), :(dom_all(b)),
    :(dom_some(b)), :(dom_guarded(b, x) == 0), :(dom_twice(b, x) > 0),
    :(bits(x, 1, 3) == 3), :(bits(x, y, 2) == 0), :(bits(x, 0, y) >= 0), :(Int8(bits(x, 3, 7)) == 1),
    :(reverse_bits(x, 4) == 14), :(reverse_bits(x, y) == 0), :(UInt8(reverse_bits(x, 8)) > 0),
    :(t1(q) == 7), :(t1(q) > 200), :(div(t1(q), x) >= 0), :(t7(q) == t1(q)),
    :(t2(m, x, 1) == 1), :(t2(m, 1, x) == m[1][x]), :(t4(m, x) > 2), :(t5(m[x]) == 3),
    :(t3(p, x) == 1), :(t3(p, x) == p[x].y), :(t6(p)), :(sum(t3(p, k) for k in 1:length(p)) < 0),
    :(msb_bits(b, x, 8) == 1), :(msb_bits(b, 0, x) >= 0), :(msb_bits(b, x, 4) < 16), :(msb_bits(b, 4, 12) == 0x123),
    :(msb_bits(b, 3, 3) == lsb_bits(b, 3, 3)), :(top_bits(b) == 2),
    :(maximum(v) == 3), :(minimum(v) <= maximum(v)), :(minimum(v) < 0), :(maximum(k -> k * 2, 1:(x % 5)) == 6),
    :(minimum(b) == 0x00), :(maximum(Int64(e) for e in b) > 100), :(minimum(k -> div(6, k), 0:(x % 3)) == 3),
    :(largest(v) > 2),
    :(findfirst(k -> v[k] == 0, 1:length(v)) === nothing), :(findfirst(k -> v[k] > 1, eachindex(v)) !== nothing),
    :(isnothing(findfirst(k -> div(6, k - 2) > 0, 1:3))), :(something(findfirst(k -> v[k] > 1, 1:length(v)), 0) == 2),
    :(something(findfirst(k -> k * k > x, 1:5), -1) == 3), :(something(findfirst(k -> k > 2, 2:6), 0) == 2),
    :(first_zero(v) == 0),
    :(haskey(h, Int16(1))), :(haskey(h, x)), :(h[Int16(5)] == -7), :(h[Int16(x % 7)] > 0),
    :(get(h, Int16(x % 7), Int32(9)) == 9), :(length(h) == 3), :(isempty(h)), :(!isempty(h) || length(h) == 0),
    :(h[Int16(1)] + 1 > 10), :(dict_total(h) > 5),
    :(popcount(x) == 3), :(else_scan(v, x, y % 5) == 2), :(else_scan(v, x, y % 5) == 3), :(length(eliminated(v, v, mod(x, 4))) < length(v)), :(eliminated(v, v, mod(x, 4)) == BigInt[0, 0]), :(low_nibble(x) == 3), :(rev_byte(x) > 0), :(popcount(x) > 0 || x == 0), :(issorted(v)), :(!issorted(v) || length(v) < 3),
]

@spec function guarded_steps(n::Int64)
    @decreases n
    return n <= 0 ? 0 : div(1, 0 <= n <= 100 ? 1 : 0) + guarded_steps(n - 1)
end

nested_sum(body, depth) = foldr((k, inner) -> :(sum($inner for $(Symbol(:k, k)) in 1:1)), 1:depth; init = body)

const LAZY_EXPRS = Any[
    :(lsb_bits(b, 0, typemax(Int64)) >= 0), :(lsb_bits(b, 0, 63) >= 0), :(lsb_bits(b, 0, 63) < 0),
    :(all(k -> k < 3, 1:typemax(Int64))), :(all(k -> 6 ÷ (k - 2) != 7, 1:typemax(Int64))),
    :(any(k -> k == 2, 1:typemax(Int64))), :(any(k -> 6 ÷ (k - 2) == 7, 1:typemax(Int64))),
    :(all(k -> k > 0, 1:100_000)), :(all(k -> k < 100_000, 1:100_000)), :(all(k -> 1 ÷ (k - 100_000) <= 0, 1:100_000)),
    :($(nested_sum(:k30, 30)) == 1), :($(nested_sum(:k30, 30)) == 2), :($(nested_sum(:(6 ÷ (k30 - 1)), 30)) == 6),
    :(guarded_steps(100) == 100), :(guarded_steps(3) == 2), :(guarded_steps(typemax(Int64)) == 0),
]

@spec exact_square(x::VjlReal) = x * x

const REAL_CASES = [
    (:(VjlReal(0x1p53 + 1.0) == VjlReal(0x1p53) + 1), :false),
    (:(VjlReal(-0.0) == 0), :true),
    (:(VjlReal(Inf) == VjlReal(Inf)), :undefined),
    (:(!(VjlReal(NaN) < 0)), :undefined),
    (:(VjlReal(1) / 0 == 0), :undefined),
    (:(gamma(VjlReal(-2)) > 0), :undefined),
    (:(gamma(VjlReal(1)) == 1), :true),
    (:(all(t -> exact_square(t) >= 0, closedinterval(0, 1))), :true),
    (:(all(t -> t * (1 - t) <= 0, closedinterval(0, 1))), :false),
    (:(all(t -> VjlReal(1) / t > 0, closedinterval(1, 0))), :true),
    (:(any(t -> t == 0, closedinterval(1, 0))), :false),
    (:(any(t -> VjlReal(1) / t > 0, closedinterval(0, 1))), :undefined),
]

const EXPECTED = Dict{Any,Any}(
    :(sum_twice(c, c) > 255) => :(4 * Int(c) > 255),
    :(byte_total(b) == x) => :(sum(Int64.(b); init = 0) == x),
    :(sum(t3(p, k) for k in 1:length(p)) < 0) => :(sum((t3(p, k) for k in 1:length(p)); init = 0) < 0),
    :(guarded_div(x, y) == 0) => :(y == 0 || div(big(x), y) == 0),
    :(unguarded_shift(UInt64(c), y) == 0) => :(y < 0 ? :undefined : UInt64(c) << y == 0),
    :(window_end(window(x, y)) > 0) => :(big(x) + y > 0),
    :(wide_sum(v, x) > 100) => :(40 * big(v[x]) - 780 > 100),
    :(x + y == y + x) => true,
    :(x * y > x) => :(big(x) * y > x),
    :(x - y < 0) => :(x < y),
    :(x ÷ y == 0) => :(div(big(x), y) == 0),
    :(fld(x, y) <= div(x, y)) => :(iszero(y) ? :undefined : true),
    :(-x == x) => :(iszero(x)),
    :(abs(x) >= 0) => true,
    :(x^2 >= 0) => true,
    :(x < y <= 2x) => :(x < y && y <= 2big(x)),
    :(iszero(x * y)) => :(iszero(x) || iszero(y)),
    :(sum(v) == x) => :(sum(big, v; init=big(0)) == x),
    :(admissible_count(v, x, y)) => :(isempty(v) ? x < y && 0 <= y : admissible_count(v, x, y)),
    :(!admissible_count(v, x, y)) => :(!(isempty(v) ? x < y && 0 <= y : admissible_count(v, x, y))),
    :(sum(v[k] for k in 1:length(v)) > 0) => :(sum(big, v; init=big(0)) > 0),
    :(x + 1 > x) => true,
    :(2x == x + x) => true,
    :(x * x >= 0) => true,
    :(-x != x || x == 0) => true,
    :(abs(x) == abs(-x)) => true,
    :(x - y + y == x) => true,
    :(Int8(x % 100) * Int8(2) == 2 * Int8(x % 100)) => true,
    :(sum(v) >= x) => :(sum(big, v; init=big(0)) >= x),
    :(sum(v[k] * 2 for k in 1:length(v)) == 2 * sum(v)) => true,
    :(x^3 == x * x * x) => true,
    :(xor(x, y) == (x | y) - (x & y)) => :(big(xor(x, y)) == big(x | y) - big(x & y)),
    :(~x == -x - 1) => true,
    :(x << 1 == x * 2 || x > 2^62 || x < -2^62) => :((x << 1) == 2big(x) || x > 2^62 || x < -2^62),
    :(y < 0 || x >> (y % 70) <= abs(x)) => :(y < 0 || (x >> (y % 70)) <= abs(big(x))),
    :(Point(x + y, y).x == x + y) => :(typemin(Int64) <= big(x) + y <= typemax(Int64) ? true : :undefined),
    :(Int64[x + y][1] == x + y) => :(typemin(Int64) <= big(x) + y <= typemax(Int64) ? true : :undefined),
    :(length(eliminated(v, v, mod(x, 4))) < length(v)) =>
        :(length(v) >= 2 && mod(x, 4) < 2 ? :undefined : !isempty(v)),
    :(eliminated(v, v, mod(x, 4)) == BigInt[0, 0]) =>
        :(length(v) >= 2 && mod(x, 4) < 2 ? :undefined : eliminated(v, v, mod(x, 4)) == [0, 0]),
    :(1 ^ (1-2) == 1) => QuoteNode(:undefined),
    :((-1)^(-1) == -1) => QuoteNode(:undefined),
    :(true || (-1)^(-1) == -1) => true,
    :(machine_integer(2^63) == machine_integer(typemax(Int64) + 1)) => true,
    :(machine_integer(2^63)) => true,
    :(machine_integer(x + 1)) => true,
    :(machine_integer(big(x) + 1)) => false,
    :(any(i -> 3 ÷ i > 0, [1, 0])) => true,
    :(any(i -> 3 ÷ i > 0, [0, 1])) => QuoteNode(:undefined),
    :(all(i -> 3 ÷ i > 0, [-1, 0])) => false,
    :(all(i -> 3 ÷ i > 0, [0, -1])) => QuoteNode(:undefined),
    :((x == 0) == any(i -> 3 ÷ i > 0, [1, 0])) => :(x == 0),
    :((x == 0) == any(i -> 3 ÷ i > 0, [0, 1])) => QuoteNode(:undefined),
)
