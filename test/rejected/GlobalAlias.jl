# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

module Sub
counter::Int64 = 0
bump() = (global counter = 5; nothing)
end
import .Sub: counter as alias, bump
function f()
    @ensures result == old(alias)
    bump()
    return alias
end
