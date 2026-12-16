function double(n::Int64)
    @requires n >= 0
    @ensures result == big(2) * n
    return n + n
end
