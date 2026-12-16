# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function vjl_command()
    configured = get(ENV, "VJL", "")
    isempty(configured) || return configured
    checkout = joinpath(dirname(dirname(@__DIR__)), "bin", "vjl")
    isfile(checkout) && return checkout
    found = Sys.which("vjl")
    found === nothing && error("cannot find vjl: put it on PATH or set ENV[\"VJL\"] to its path")
    return found
end

function verify_package(target; options = String[], io::IO = stdout)
    dir = target isa Module ? pkgdir(target) : String(target)
    dir === nothing && error("$target is not loaded from a package directory")
    environment = filter(p -> !(first(p) in ("JULIA_PROJECT", "JULIA_LOAD_PATH")), ENV)
    cmd = setenv(`$(vjl_command()) verify --package $dir $options`, environment)
    out = IOBuffer()
    proc = run(pipeline(ignorestatus(cmd); stdout = out, stderr = out))
    print(io, String(take!(out)))
    return success(proc)
end
