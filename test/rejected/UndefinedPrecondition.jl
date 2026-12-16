function positive_at(v::Vector{Int64}, i::Int64)
    @requires v[i] > 0
    @ensures result > 0
    return v[i]
end
