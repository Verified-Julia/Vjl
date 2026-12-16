@model Int64 Int8

function ident(x::Int64)
    @ensures result < 200
    return x
end
