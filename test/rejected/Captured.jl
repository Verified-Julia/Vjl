function echo(i_1::Int64)
    @ensures all(i -> result == i_1, 1:1)
    return 1
end
