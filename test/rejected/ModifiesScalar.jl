# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function bump(i::Int64)
    @modifies i
    @requires i < 100
    @ensures result == i + 1
    return i + 1
end
