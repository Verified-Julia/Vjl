@spec function climb(n::Int64)
    @decreases n
    return n <= 0 ? 0 : climb(n + 1)
end

function start(n::Int64)
    @ensures result == climb(n)
    return climb(n)
end
