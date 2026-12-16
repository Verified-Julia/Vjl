buf::Vector{Int64} = [1, 2, 3]

function renew()
    @ensures buf != old(buf)
    global buf = copy(buf)
    return nothing
end
