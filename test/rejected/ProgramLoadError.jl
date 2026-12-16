function half(n::Int64)
    @ensures result == n ÷ 2
    return n ÷ 2
end

error("this program fails while it is loaded")
