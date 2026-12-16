# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

const LEAN_REVISION = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"

struct PinnedLean
    sysroot::String
    target::Union{Nothing,String}
end

function pinned_lean(sysroot)
    lean = joinpath(sysroot, "bin", "lean")
    code, revision = run_capture(`$lean --githash`)
    code == 0 || throw(Failure("infrastructure-error", "cannot identify the Lean revision: $revision"))
    strip(revision) == LEAN_REVISION ||
        throw(Failure("infrastructure-error", "a verdict needs Lean revision $LEAN_REVISION; this toolchain reports $(strip(revision))"))
    code, version = run_capture(`$lean --version`)
    target = code == 0 ? match(r"^Lean \(version [^,]+, ([A-Za-z0-9_]+(?:-[A-Za-z0-9_.]+)+), commit ", strip(version)) : nothing
    return PinnedLean(sysroot, isnothing(target) ? nothing : String(target[1]))
end

function library_receipt_path(root, lean::PinnedLean)
    isnothing(lean.target) && return nothing
    return joinpath(root, "compiler", "lean-library", lean.target * ".tsv")
end

const LIBRARY_BUILD = """
name = "vjl"
[[lean_lib]]
name = "Vjl"
srcDir = "lean"
globs = ["Vjl.*"]
moreLeanArgs = ["-j1"]
[[lean_exe]]
name = "vjl-check"
root = "VjlCheck"
srcDir = "lean"
supportInterpreter = true
moreLinkArgs = ["-lleanshared"]
"""

function library_sources(root)
    dir = joinpath(root, "lean")
    sources = Dict(name => read(module_file(dir, name, ".lean")) for name in ("Vjl", "VjlCheck"))
    for (subdir, _, files) in walkdir(joinpath(dir, "Vjl")), file in files
        endswith(file, ".lean") || continue
        path = joinpath(subdir, file)
        name = replace(splitext(relpath(path, dir))[1], '/' => '.')
        sources[name] = read(path)
    end
    return sources
end

function library_input(sources, lean::PinnedLean)
    io = IOBuffer()
    println(io, LEAN_REVISION, '\t', something(lean.target, "unknown"), '\t', bytes2hex(sha256(LIBRARY_BUILD)))
    for name in sort!(collect(keys(sources)))
        println(io, name, '\t', bytes2hex(sha256(sources[name])))
    end
    return bytes2hex(sha256(take!(io)))
end

function compile_library(work, sources, sysroot)
    dir = mkpath(joinpath(work, "library-build"))
    for (name, source) in sources
        path = module_file(joinpath(dir, "lean"), name, ".lean")
        mkpath(dirname(path))
        write(path, source)
    end
    write(joinpath(dir, "lakefile.toml"), LIBRARY_BUILD)
    lake = joinpath(sysroot, "bin", "lake")
    env = Dict("HOME" => dir, "TMPDIR" => mkpath(joinpath(work, "tmp")),
               "PATH" => joinpath(sysroot, "bin") * ":/usr/bin:/bin", "LEAN_SYSROOT" => sysroot)
    code, out = run_capture(Cmd(`$lake --no-cache build Vjl vjl-check`; dir, env))
    code == 0 || throw(Failure("infrastructure-error", "building the private VJL library failed:\n$out"))
    return joinpath(dir, ".lake", "build")
end

function library_artifact(build, name)
    name == "VjlCheck" && return joinpath(build, "bin", "vjl-check")
    return module_file(joinpath(build, "lib", "lean"), name, ".olean")
end

function library_receipt(input, sources, objects)
    io = IOBuffer()
    println(io, "source-tree\t", input)
    for name in sort!(collect(keys(sources)))
        digest = open(sha256, library_artifact(objects, name))
        println(io, name, '\t', bytes2hex(digest))
    end
    return String(take!(io))
end

function copy_certified_library(dest, sources, input, receipt, objects)
    isfile(receipt) || return "there is no receipt $receipt"
    stale = "the receipt $receipt does not match the sources under lean/; record it with `julia --project=compiler test/lean_library.jl --record`"
    lines = readlines(receipt)
    names = sort!(collect(keys(sources)))
    length(lines) == length(names) + 1 && lines[1] == "source-tree\t$input" || return stale
    for (name, line) in zip(names, @view lines[2:end])
        parts = split(line, '\t')
        length(parts) == 2 && parts[1] == name || return stale
        path = library_artifact(objects, name)
        isfile(path) || return "$path is missing; run `lake build Vjl vjl-check`"
        bytes = read(path)
        bytes2hex(sha256(bytes)) == parts[2] || return "$path differs from the receipt; run `lake build Vjl vjl-check`"
        target = library_artifact(dest, name)
        mkpath(dirname(target))
        write(target, bytes)
        name == "VjlCheck" && chmod(target, 0o500)
    end
    return nothing
end

function private_library(work, lean::PinnedLean; root = ROOT)
    sources = library_sources(root)
    input = library_input(sources, lean)
    receipt = library_receipt_path(root, lean)
    objects = joinpath(root, ".lake", "build")
    dir = mkpath(joinpath(work, "library"))
    mismatch = isnothing(receipt) ? "Lean reports no native target" : copy_certified_library(dir, sources, input, receipt, objects)
    cached = isnothing(mismatch)
    if !cached
        println(stderr, "vjl: building the VJL library from source for this verdict (about a minute) because ", mismatch)
        dir = compile_library(work, sources, lean.sysroot)
    end
    modules = joinpath(work, "library-modules")
    names = sort!(filter(!=("VjlCheck"), collect(keys(sources))))
    write(modules, join(names, '\n'))
    return (; library = joinpath(dir, "lib", "lean"), modules, checker = library_artifact(dir, "VjlCheck"), cached)
end
