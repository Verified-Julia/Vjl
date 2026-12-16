function nonpositive_two(x::Int64)
    if x <= 0
        @requires x == 0
        @ensures result == 2
        return 2
    end
    return 2
end
