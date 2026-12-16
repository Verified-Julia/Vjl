mutable struct Counter
    @atomic count::Int64
end

function update_count(n::Int64)
    @ensures result == n
    c = Counter(0)
    c.count = n
    return c.count
end
