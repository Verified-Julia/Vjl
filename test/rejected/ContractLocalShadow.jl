const LIMIT = 10

function clampit(x::Int64)
    @ensures result == LIMIT
    LIMIT = x
    return 10
end
