struct Box
    x::Any
end
kind(x::Vector{Int64}) = 1
kind(x) = 2
unbox(b::Box) = kind(b.x)
function choose(v::Vector{UInt64})
    @ensures result == 1
    return unbox(Box(v))
end
