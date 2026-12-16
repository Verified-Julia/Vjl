length(v::Vector{Int64}) = 42
function f(v::Vector{Int64})
    @ensures result == length(v)
    return lastindex(v)
end
