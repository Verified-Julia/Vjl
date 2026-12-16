function caught_inline_bits(n::Int64)
    @requires n == 1
    @ensures result
    try
        v = Vector{Tuple{UInt8,UInt64}}(undef, n)
        v[n]
        return false
    catch
        return true
    end
end
