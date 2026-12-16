calls::Int64 = 0

function bump()
    global calls
    calls = calls + 1
    return nothing
end

function reset_and_bump(x::Int64)
    @requires 0 <= calls < 1000
    @ensures calls == old(calls) + 1
    calls = 0
    bump()
    return x
end
