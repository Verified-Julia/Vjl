function dictionary_small_put!(d::Dict{Int64,Int128}, key::Int64, value::Int128)
    @modifies d
    @ensures result == value
    if length(d) < 1 << 52 || haskey(d, key)
        d[key] = value
        return d[key]
    end
    return value
end
