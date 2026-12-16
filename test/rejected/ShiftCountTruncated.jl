function shift_past_width(x::Int8, n::UInt64)
    @requires x == 1 && n == 257
    @ensures result == 0
    return x << n
end
