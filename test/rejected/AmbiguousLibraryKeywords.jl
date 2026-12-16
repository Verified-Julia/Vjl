# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

record_sample(x::Int64; selected::Integer) = x

@library function record_sample(x::Int64; selected::Integer)::Int64
    @ensures result == x
end

@library function record_sample(x::Int64; selected::Bool)::Int64
    @ensures result == x
end

function measured(x::Int64, selected::Bool)
    @ensures result == x
    return record_sample(x; selected)
end
