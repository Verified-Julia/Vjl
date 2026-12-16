function total(v::Vector{Any})
    @ensures true
    s = 0
    for x in v
        s += x
    end
    return s
end
