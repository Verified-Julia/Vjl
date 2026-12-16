# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function where_am_i(n::Int64)
    @ensures result == 2
    return nameof(@__MODULE__) === :Main ? 1 : 2
end
