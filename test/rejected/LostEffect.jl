function pusher(v::Vector{Int64})
    push!(v, 1)
    error("x")
end

function unchanged(v::Vector{Int64})
    @modifies v
    @ensures result == length(v) && v == old(v)
    try
        pusher(v)
    catch
    end
    return length(v)
end
