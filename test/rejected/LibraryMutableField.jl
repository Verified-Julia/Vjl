# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

mutable struct Counter
    value::Int64
end

function set_seven!(c::Counter)
    c.value = 7
    return nothing
end

@library function set_seven!(c::Counter)::Nothing
    @modifies c
    @ensures c.value == 7
end

function cached_read(c::Counter)
    @modifies c
    @ensures result == c.value
    saved = c.value
    set_seven!(c)
    return saved
end
