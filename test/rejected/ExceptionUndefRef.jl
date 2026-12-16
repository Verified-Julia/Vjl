mutable struct Holder
    x::Vector{Int64}
    Holder() = new()
end

function read_unset(n::Int64)
    @ensures result == 2
    h = Holder()
    try
        return length(h.x)
    catch e
        return e === UndefRefError() ? 1 : 2
    end
end
