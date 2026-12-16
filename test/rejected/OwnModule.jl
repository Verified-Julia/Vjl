# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function f(x::Int64)
    @ensures result == 7
    m = @__MODULE__
    return m === Main ? 1 : 7
end
