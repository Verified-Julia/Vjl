struct P{T}
    x::T
end
kind(p::P{Int64}) = 1
kind(p::P{Bool}) = 2
function choose(b::Bool)
    @ensures result == 2
    x = b ? P{Int64}(1) : P{Bool}(true)
    return kind(x)
end
