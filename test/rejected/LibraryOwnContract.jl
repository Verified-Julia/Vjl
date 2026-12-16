function successor(x::Int64)
    @requires x < 100
    @ensures result == x + 1
    return x + 1
end

@library function successor(x::Int64)::Int64
    @ensures result == x
end

function same(x::Int64)
    @requires x < 100
    @ensures result == x
    return successor(x)
end
