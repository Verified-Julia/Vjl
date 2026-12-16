function scaled(x::Int64; k::Int64 = 1)
    @requires 0 <= x < 100 && 0 <= k < 100
    @ensures result == x * k
    return x * k
end
