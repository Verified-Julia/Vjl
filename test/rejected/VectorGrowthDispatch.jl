function grow_dispatched_caught!(a::Vector{Int64}, take_wide::Bool, x::Int64, narrow::Int8)
    @modifies a
    @requires take_wide && length(a) < typemax(Int64)
    @ensures result
    item = take_wide ? x : narrow
    try
        push!(a, item)
        return true
    catch
        return false
    end
end
