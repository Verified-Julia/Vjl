function successor(n::BigInt)
    @requires 0 <= n
    @ensures n < result
    return n + 1
end

function bounds(n::BigInt)
    @requires 0 <= n
    @ensures result[1] < result[2]
    return (n, n + 1)
end
