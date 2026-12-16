# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function f(result::Int64)
    @requires result == 1
    @ensures result == 2
    return result + 1
end
