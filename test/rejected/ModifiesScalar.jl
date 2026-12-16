function bump(i::Int64)
    @modifies i
    @requires i < 100
    @ensures result == i + 1
    return i + 1
end
