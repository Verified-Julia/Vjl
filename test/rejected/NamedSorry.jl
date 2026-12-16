# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function named_sorry(sorry::Int64)
    @requires sorry < 100
    @ensures result == sorry + 1
    return sorry
end
