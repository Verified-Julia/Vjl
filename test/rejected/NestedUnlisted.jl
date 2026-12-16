struct Stack
    items::Vector{Int64}
    limit::Int64
end

function clear_first(s::Stack)
    @requires 1 <= length(s.items)
    @ensures result == 0
    s.items[1] = 0
    return 0
end
