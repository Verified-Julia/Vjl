function disputed_array_boundary(n::Int64)
    @requires n == typemax(Int64)-1
    @ensures result
    try
        Vector{Nothing}(undef, n)
        return false
    catch
        return true
    end
end
