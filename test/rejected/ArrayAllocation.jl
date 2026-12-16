function unrestricted_allocation(n::Int64)
    @requires n >= 0
    @ensures result == n
    return length(zeros(UInt64, n))
end
