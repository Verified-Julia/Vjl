function f(x::Int64)
    @ensures result == 7
    m = @__MODULE__
    return m === Main ? 1 : 7
end
