# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function f(True::Bool)
    @ensures result == 1
    return True ? 1 : 2
end
