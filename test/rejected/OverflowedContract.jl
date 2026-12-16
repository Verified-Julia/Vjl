function double(n::Int64)
    @ensures result == 2n
    return n + n
end
