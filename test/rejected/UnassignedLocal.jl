# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function f(c::Bool)
    @ensures result == 1
    if c
        x = 1
    end
    return x
end
