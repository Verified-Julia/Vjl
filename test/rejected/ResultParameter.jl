function f(result::Int64)
    @requires result == 1
    @ensures result == 2
    return result + 1
end
