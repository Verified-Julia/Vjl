@library function Base.time_ns()::UInt64
    @impure
end

function elapsed()
    @ensures result == 0
    return time_ns() - time_ns()
end
