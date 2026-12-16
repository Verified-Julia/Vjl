struct Coeffs
    c::Vector{BigInt}
end

coefficient_count(p::Coeffs) = length(p.c)

@model Coeffs Vector{BigInt}

@library function coefficient_count(p::Coeffs)::Int64
    @ensures result == length(p)
end

function row_count(p::Coeffs)
    @requires length(p) >= 1
    @ensures result == length(p)
    return coefficient_count(p)
end
