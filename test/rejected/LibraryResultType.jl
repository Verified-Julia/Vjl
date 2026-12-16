low_byte(x::Int64) = x % UInt8

@library function low_byte(x::Int64)::Int64
    @ensures result == x
end

function next_byte(x::Int64)
    @requires 0 <= x <= 1000
    @ensures result == x + 1
    return low_byte(x) + 1
end
