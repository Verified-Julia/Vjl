function boom(x::Float64)
    @ensures result == true
    try
        throw((log(x); 1))
    catch e
        return e isa Int64
    end
end
