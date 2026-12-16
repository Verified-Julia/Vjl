@library function Base.time_ns()::UInt64
    @impure true
end

function elapsed()
    @ensures result >= 0
    return time_ns() - time_ns()
end
