# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function only_head(a::Int64, rest::Int64...)
    @ensures result == a
    return a
end

@instance only_head(::Int64)
