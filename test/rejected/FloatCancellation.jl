function cancel(x::Float64)
    @ensures result == 0.0
    return x - x
end
