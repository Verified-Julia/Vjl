mutable struct Counter
    n::Int64
end
total::Int64 = 0
function bump!(c::Counter)
    @modifies c
    @requires 0 <= c.n < 1000 && 0 <= total < 1000
    @ensures c.n == old(c).n + 1 && total == old(total) + 1
    c.n += 1
    global total += 1
    return nothing
end
