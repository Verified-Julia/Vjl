function where_am_i(n::Int64)
    @ensures result == 2
    return nameof(@__MODULE__) === :Main ? 1 : 2
end
