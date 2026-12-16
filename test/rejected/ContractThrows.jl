function zero(n::Int64)
    @ensures result == div(n, n) - 1
    return 0
end
