# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function refl(v::Vector{Float64})
    @ensures v == v
    return 0
end
