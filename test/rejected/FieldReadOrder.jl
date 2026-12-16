mutable struct Reading
    value::Int64
end

function read_value(n::Int64, ordered::Bool)
    @ensures result == n
    r = Reading(n)
    return getfield(r, :value, ordered ? :acquire : :not_atomic)
end
