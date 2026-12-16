function first_of(a::Int64, rest::Int64...)
    @requires rest > 0
    @ensures result == a
    return a
end

@instance first_of(::Int64, ::Int64, ::Int64)
