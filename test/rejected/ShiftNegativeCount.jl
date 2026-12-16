function shift_signed(x::UInt64, n::Int64)
    @requires x == 1 && -3 <= n <= 3
    @ensures result >= 1
    return x << n
end
