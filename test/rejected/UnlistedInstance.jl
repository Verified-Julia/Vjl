# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function first_element(xs::Vector)
    @requires !isempty(xs)
    @ensures result == xs[1]
    return xs[1]
end
