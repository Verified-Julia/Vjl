function must_be_positive(n::Int64)
    @ensures result == n
    n > 0 || throw(ArgumentError("not positive"))
    return n
end
