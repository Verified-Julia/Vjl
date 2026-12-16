struct Rejected
    code::Int64
end

function classify(x::Float64)
    @ensures result == 1
    try
        log(x)
        throw(Rejected(1))
    catch e
        return e isa Rejected ? e.code : 0
    end
end
