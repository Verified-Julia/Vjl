struct Wide
    x::Int64
end

function narrow(p::Wide)
    @ensures result == Int64(UInt8(p.x))
    return p.x
end
