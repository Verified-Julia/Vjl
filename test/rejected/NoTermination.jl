function spin(n::Int64)
    @ensures result == 0
    while n > 0
        @invariant true
        @decreases n
        n = n
    end
    return 0
end
