# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

@spec function fact_spec(n::BigInt)
    @decreases n
    return n <= 0 ? big(1) : n * fact_spec(n - 1)
end

function fact(n::Int64)
    @requires n >= 0
    @ensures result == fact_spec(big(n))
    @decreases n
    if n == 0
        return big(1)
    end
    return n * fact(n - 1)
end
