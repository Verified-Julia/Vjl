# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function echo(i_1::Int64)
    @ensures all(i -> result == i_1, 1:1)
    return 1
end
