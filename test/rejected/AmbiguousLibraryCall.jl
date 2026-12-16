# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

record_sample(x::Int64) = x

@library function record_sample(sample::Int64)::Int64
    @ensures result == sample
end

@library function record_sample(reading::Int64)::Int64
    @ensures result == reading
end

function measured(x::Int64)
    @ensures result == x
    return record_sample(x)
end
