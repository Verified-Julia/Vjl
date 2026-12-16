# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function root_message(x::Float64)
    @ensures result == (x < 0.0)
    try
        sqrt(x)
        return false
    catch e
        e isa DomainError && e.msg isa String && return true
        return false
    end
end
