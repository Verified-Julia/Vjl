function quotient(a::Int64, b::Int64)
    @requires a >= 0 && b >= 0
    @ensures result * b <= a
    return div(a, b)
end
