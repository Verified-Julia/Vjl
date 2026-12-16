# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

struct E end
function f(b::Bool)
    @ensures result == 2
    x = b ? E() : 1
    if x isa E
        return 1
    else
        return 2
    end
end
