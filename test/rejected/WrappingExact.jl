function wadd(a::Int64, b::Int64)
    @ensures result == a + b
    return a + b
end
