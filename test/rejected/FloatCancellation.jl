# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function cancel(x::Float64)
    @ensures result == 0.0
    return x - x
end
