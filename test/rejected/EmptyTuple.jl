function emptytup(p::Tuple{Tuple{},Int64}, b::Bool)
    @ensures result == 0
    y = b ? p : (true, 1)
    return y isa Tuple{Tuple{},Int64} ? 1 : 0
end
