function opened(x::Int64)
    @ensures result == x
    return x
end
