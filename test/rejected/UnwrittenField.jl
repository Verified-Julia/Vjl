mutable struct Partial
    id::Int64
    window::Tuple{Int64,Int64}
    Partial(id::Int64) = new(id)
end

function unwritten_window(id::Int64)
    @ensures result == 0
    p = Partial(id)
    return p.window[1]
end
