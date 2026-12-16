struct R
    x::Int64
end
Base.:(==)(a::R, b::R) = false
function f(a::R)
    @ensures result == (a == a)
    return true
end
