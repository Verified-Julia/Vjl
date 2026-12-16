function power(b::BigInt, n::Int64)
    @requires n >= 0
    @ensures result == b^n
    acc = big(1)
    for i in 1:n
        @invariant acc == b^(i - 1)
        @decreases n - i
        acc *= b
    end
    return acc
end
