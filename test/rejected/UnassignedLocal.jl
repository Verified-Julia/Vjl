function f(c::Bool)
    @ensures result == 1
    if c
        x = 1
    end
    return x
end
