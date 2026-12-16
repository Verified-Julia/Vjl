struct P
    x::Int64
    P(x::Int64) = new(x < 0 ? 0 : x)
end
function f(a::Int64)
    @ensures P(a).x == result
    return a
end
