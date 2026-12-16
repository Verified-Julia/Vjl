function grow_and_shrink!(a::Vector{Int64}, x::Int64)
    @requires length(a) < typemax(Int64)
    @ensures result == x
    push!(a, x)
    return pop!(a)
end
