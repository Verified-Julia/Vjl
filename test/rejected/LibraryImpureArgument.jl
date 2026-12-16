# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

@library function Base.time_ns()::UInt64
    @impure true
end

function elapsed()
    @ensures result >= 0
    return time_ns() - time_ns()
end
