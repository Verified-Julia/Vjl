function test(b::Bool)
    @ensures result == true
    x = b ? Int64[] : UInt64[]
    return x isa Vector{Int64}
end
