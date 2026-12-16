function twice(x::Int64)
    @requires 0 <= x < 2^40
    @ensures result == 2x && undefined_name(x)
    return x + x
end
