function late_guard(x::Int64)
    y = x + 1
    @requires y == 1
    @ensures result == y
    return y
end
