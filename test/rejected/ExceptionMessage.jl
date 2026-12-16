function error_message(n::Int64)
    @ensures result == (n > 0 ? 1 : 2)
    try
        n > 0 || error("not positive")
        return 1
    catch e
        e isa ErrorException && e.msg == "negative" && return 2
        return 3
    end
end
