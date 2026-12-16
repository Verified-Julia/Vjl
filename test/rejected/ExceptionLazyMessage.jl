function root_message(x::Float64)
    @ensures result == (x < 0.0)
    try
        sqrt(x)
        return false
    catch e
        e isa DomainError && e.msg isa String && return true
        return false
    end
end
