n::Int64 = 0
readn() = n
function same(n::Int64)
    @ensures result == n
    return readn()
end
