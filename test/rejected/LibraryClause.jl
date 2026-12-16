identity_value(x::Int64) = x

@library function identity_value(x::Int64)::Int64
    if x < 0
        @requires x == 0
    end
    @ensures result == x
end

function read_value(x::Int64)
    @ensures result == x
    return identity_value(x)
end
