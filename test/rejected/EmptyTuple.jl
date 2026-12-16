# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function emptytup(p::Tuple{Tuple{},Int64}, b::Bool)
    @ensures result == 0
    y = b ? p : (true, 1)
    return y isa Tuple{Tuple{},Int64} ? 1 : 0
end
