function only_head(a::Int64, rest::Int64...)
    @ensures result == a
    return a
end

@instance only_head(::Int64)
