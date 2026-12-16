@spec double(x::Int64) = 2 * x

function triple(x::Int64)
    @requires 0 <= x <= 1000
    @ensures result == double(x)
    return 3 * x
end
