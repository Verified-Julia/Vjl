function checked_dimension(n::Int64)
    @ensures result == n
    n > 63 && throw(ArgumentError("dimension $n exceeds the limit for $UInt64"))
    return n
end
