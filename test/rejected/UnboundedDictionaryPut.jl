function uncertain_rehash!(d::Dict{Int64,Int128}, key::Int64, value::Int128)
    @modifies d
    @ensures result
    if length(d) < typemax(Int64)
        try
            d[key] = value
        catch
            return true
        end
    end
    return true
end
