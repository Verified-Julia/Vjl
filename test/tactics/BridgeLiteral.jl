function bounded_index(buf::Vector{UInt8}, n::Int64)
    @requires 0 <= n && n <= length(buf) && length(buf) < 2^56
    @ensures result == n
    return n
end
