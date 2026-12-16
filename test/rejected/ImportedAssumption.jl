function identity_int(x::Int64)
    @ensures result == x
    return x
end
