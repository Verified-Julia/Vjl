struct E end
function f(b::Bool)
    @ensures result == 2
    x = b ? E() : 1
    if x isa E
        return 1
    else
        return 2
    end
end
