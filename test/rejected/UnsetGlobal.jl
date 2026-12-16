global g::Int64
function f()
    @ensures result == g
    return g
end
