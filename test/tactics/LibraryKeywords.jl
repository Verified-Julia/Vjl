# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

select_value(x::Int64; select::Union{Bool,Int64}, alternative::Int64) =
    select isa Bool ? (select ? alternative : x) : select

@library function select_value(x::Int64; select::Bool, alternative::Int64)::Int64
    @ensures result == (select ? alternative : x)
end

@library function select_value(x::Int64; select::Int64, alternative::Int64)::Int64
    @ensures result == select
end

@library function select_value(x::Int64; alternative::Int64, select::Int64)::Int64
    @ensures result == select
end

function choose(x::Int64, y::Int64, selected::Bool)
    @ensures result == (selected ? y : x)
    return select_value(x; alternative = y, select = selected)
end
