function get_or(v::Vector{Int64}, i::Int64)
    @ensures result == ((1 <= i && i <= length(v)) ? v[i] : -1)
    try
        return @inbounds v[i]
    catch
        return -1
    end
end
