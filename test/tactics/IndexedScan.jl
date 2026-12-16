function contains_negative(xs::Vector{Int64})
    @ensures result == any(x -> x < 0, xs)
    cursor = 0
    found = false
    while cursor < length(xs)
        cursor += 1
        found = found || xs[cursor] < 0
    end
    return found
end
