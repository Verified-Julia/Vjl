function clear_first(v::Vector{Int64})
    @requires !isempty(v)
    @ensures true
    v[1] = 0
    return nothing
end
