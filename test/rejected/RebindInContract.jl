function same(x::Int64, y::Int64)
    @requires x == 1 && y == 2
    @ensures begin x = y; x == y end && x == 1
    return x
end
