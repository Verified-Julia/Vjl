function failed_array(v::Vector{Int64}, i::Int64)
    @ensures result == (1 <= i <= length(v) ? 0 : 2)
    try
        v[i]
        return 0
    catch e
        e isa BoundsError || return -1
        return e.a isa Int64 ? 2 : 1
    end
end
