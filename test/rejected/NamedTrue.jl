function f(True::Bool)
    @ensures result == 1
    return True ? 1 : 2
end
