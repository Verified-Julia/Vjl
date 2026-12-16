struct S
    x::BigInt
end
function f(a::Tuple{S}, b::Tuple{S})
    @requires a[1].x == b[1].x
    @ensures result == (a == b)
    return true
end
