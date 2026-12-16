function missing_key(key::Int16)
    @ensures result == 0
    d = Dict{Int16,Int32}()
    return d[key]
end
