struct P
    x::Int64
end
function (p::P)(y::Int64)
    @ensures result == 0
    return 1
end
function Base.length(p::P)
    @ensures result == 0
    return 1
end
function P(a::Int64, b::Int64)
    @ensures result.x == 0
    return P(1)
end
function g(a::Int64)
    @ensures result == a
    return a
end
