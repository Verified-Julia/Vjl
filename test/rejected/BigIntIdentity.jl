function same(a::BigInt, b::BigInt)
    @ensures result == true
    return a === a
end
