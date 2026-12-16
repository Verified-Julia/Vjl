function f(v::Vector{Int64}, length::Int64)
    @ensures result == length(v)
    return size(v)[1]
end
