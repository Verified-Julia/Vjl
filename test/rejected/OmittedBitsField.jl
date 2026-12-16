# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

mutable struct PartialReading
    index::Int64
    value::Int64
    PartialReading(index::Int64) = new(index)
end

function reading_available(v::Vector{Int64}, i::Int64)
    @ensures result
    reading = PartialReading(i)
    try
        v[i]
        reading.value
        return true
    catch
        return false
    end
end
