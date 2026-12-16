function f(a::Int64)
    @ensures result == a + 1
    return a
end
