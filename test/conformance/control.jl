# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function sum_range(a::Int64, b::Int64)
    s = big(0)
    for i in a:b
        s += i
    end
    return s
end

function count_range(a::Int8, b::Int8)
    n = 0
    for i in a:b
        n += 1
    end
    return n
end

function first_multiple(k::Int64, limit::Int64)
    found = 0
    for i in 1:limit
        i % k == 0 || continue
        found = i
        break
    end
    return found
end

function collatz_steps(n::Int64)
    steps = 0
    while n != 1
        n = n % 2 == 0 ? n ÷ 2 : 3n + 1
        steps += 1
    end
    return steps
end

function gcd_loop(a::Int64, b::Int64)
    while b != 0
        a, b = b, a % b
    end
    return a
end

swap_pair(t::Tuple{Int64,Bool}) = (t[2], t[1])
function destructure(t::Tuple{Int64,Int64,Int64})
    a, b, c = t
    return a - b + c
end
range_ends(a::Int64, b::Int64) = (first(a:b), last(a:b), length(a:b))

struct Point
    x::Int64
    y::Int64
end
mutable struct Counter
    count::Int64
end
mirror(p::Point) = Point(p.y, p.x)
manhattan(p::Point, q::Point) = abs(p.x - q.x) + abs(p.y - q.y)
function tick!(c::Counter, n::Int64)
    for i in 1:n
        c.count += i
    end
    return c
end
fact(n::Int64) = n <= 1 ? big(1) : n * fact(n - 1)
fib(n::Int64) = n < 2 ? n : fib(n - 1) + fib(n - 2)
apply_twice(n::Int64) = fib(fib(n))
nothing_at_all(n::Int64) = nothing

const CASES = Any[]
for a in Int64[-3, 0, 1, 5, 10], b in Int64[-5, 0, 1, 4, 12]
    push!(CASES, (sum_range, (a, b)), (range_ends, (a, b)), (gcd_loop, (a, b)))
end
for a in Int8[-128, -1, 0, 1, 120, 127], b in Int8[-128, 0, 3, 127]
    push!(CASES, (count_range, (a, b)))
end
for k in Int64[1, 3, 7], limit in Int64[0, 2, 10]
    push!(CASES, (first_multiple, (k, limit)))
end
for n in Int64[1, 2, 3, 6, 7, 27]
    push!(CASES, (collatz_steps, (n,)), (fact, (n,)), (nothing_at_all, (n,)))
end
for n in Int64[0, 1, 2, 5, 6]
    push!(CASES, (fib, (n,)), (apply_twice, (n,)))
end
push!(CASES, (swap_pair, ((5, true),)), (destructure, ((1, 2, 3),)), (mirror, (Point(1, -2),)),
      (manhattan, (Point(1, -2), Point(-4, 7))), (tick!, (Counter(10), 4)), (tick!, (Counter(0), 0)))
