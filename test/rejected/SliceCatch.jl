function checked_slice(v::Vector{Int64})
    @ensures result >= 0
    try
        return length(v[0:1])
    catch
        return -1
    end
end
