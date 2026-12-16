function refl(v::Vector{Float64})
    @ensures v == v
    return 0
end
