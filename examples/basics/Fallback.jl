function first_or(v::Vector{Int64}, default::Int64)
    @ensures result == (isempty(v) ? default : v[1])
    try
        w = copy(v)
        return w[1]
    catch
        return isempty(v) ? default : v[1]
    end
end
