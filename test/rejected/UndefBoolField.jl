function flags(n::Int64)
    @requires 1 <= n <= 10
    @ensures result == n
    v = Vector{Tuple{Int64,Bool}}(undef, n)
    for i in 1:n
        v[i] = (i, true)
    end
    return v[n][1]
end
