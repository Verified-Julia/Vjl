# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

const EXAMPLE_ROOT = joinpath(ROOT, "examples")

example_groups() = [joinpath(EXAMPLE_ROOT, d) for d in sort(readdir(EXAMPLE_ROOT))
                    if isdir(joinpath(EXAMPLE_ROOT, d)) && !(d in ("contracts", "packages"))]

function example_source(name)
    found = filter(isfile, [joinpath(dir, name * ".jl") for dir in example_groups()])
    length(found) == 1 || error("expected one example named $name, found $(length(found))")
    return only(found)
end
