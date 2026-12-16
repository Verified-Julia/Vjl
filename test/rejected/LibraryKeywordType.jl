flag_value(x::Int64; flag) = flag isa Bool ? x : -1

@library function flag_value(x::Int64; flag::Bool)::Int64
    @ensures result == x
end

function integer_flag(x::Int64)
    @ensures result == x
    return flag_value(x; flag = x)
end
