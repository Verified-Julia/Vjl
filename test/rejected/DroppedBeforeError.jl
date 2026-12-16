function narrow_or_fail(x::Int64)
    @ensures result == 1
    try
        UInt8(x)
        error("unreachable for small x")
    catch e
        return e isa InexactError ? 0 : 1
    end
end
