function increment(x::Int64)
    @requires x < 100
    @ensures result == x + 1
    x = x + 1
    return x
end
