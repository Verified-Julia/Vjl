function pisa2(a::Int64, b::Int64)
    @ensures result == 0
    try
        a == 7 && throw(1)
        return div(a, b)*0
    catch e
        return e isa DivideError ? 1 : 0
    end
end
