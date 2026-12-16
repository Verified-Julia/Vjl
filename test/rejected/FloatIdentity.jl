function same(x::Float64)
    @ensures result == true
    return x === x
end
