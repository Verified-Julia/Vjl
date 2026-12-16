function second(t::Tuple{Bool,Vector{Int64}})
    @ensures result == length(t[2]) + 1
    return length(t[2])
end
