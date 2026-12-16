function undef_read(n::Int64)
    @ensures result == 0
    v = Vector{BigInt}(undef, 1)
    x = v[1]
    return 0
end
