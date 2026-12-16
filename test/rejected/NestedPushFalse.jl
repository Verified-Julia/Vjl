struct Stack
    items::Vector{Int64}
    limit::Int64
end

function push_item!(s::Stack, x::Int64)
    @modifies s
    @requires length(s.items) < s.limit <= 1000000
    @ensures length(s.items) == length(old(s).items)
    push!(s.items, x)
    return nothing
end
