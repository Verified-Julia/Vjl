function read_after_write!(a::Vector{Int64}, b::Vector{Int64}, x::Int64)
    @requires length(a) == 2 && length(b) == 3
    @modifies a
    @ensures result == old(b)[1]
    a[1] = x
    return b[1]
end
