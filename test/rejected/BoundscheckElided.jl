@inline function checked_flag(i::Int64)
    r = 0
    @boundscheck r = 1
    return r
end

function flag(i::Int64)
    @ensures result == 1
    return @inbounds checked_flag(i)
end
