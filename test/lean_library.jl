# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

using VJL

function check_import(objects, sysroot, source, work)
    file = joinpath(work, "Check.lean")
    write(file, source)
    code, out = VJL.run_capture(addenv(`$(joinpath(sysroot, "bin", "lean")) $file`, "LEAN_PATH" => objects))
    code == 0 || error(out)
end

function wrong_revision(work)
    bin = mkpath(joinpath(work, "unqualified", "bin"))
    lean = joinpath(bin, "lean")
    write(lean, """#!/bin/sh
    case "\$1" in
      --print-prefix) dirname "\$(dirname "\$0")" ;;
      --githash) echo unqualified-fixture-revision ;;
      *) exit 2 ;;
    esac
    """)
    chmod(lean, 0o700)
    failure = withenv("PATH" => bin * ":" * ENV["PATH"]) do
        try
            VJL.verify(joinpath(VJL.ROOT, "examples", "basics", "Abs.jl"), nothing)
            nothing
        catch e
            e
        end
    end
    @assert failure isa VJL.Failure && failure.kind == "infrastructure-error"
    @assert occursin(VJL.LEAN_REVISION, failure.msg) && occursin("unqualified-fixture-revision", failure.msg)
end

function fixture(work, lean)
    sysroot = lean.sysroot
    lean = VJL.PinnedLean(sysroot, something(lean.target, "fixture-native-target"))
    root = mkpath(joinpath(work, "project"))
    src = mkpath(joinpath(root, "lean", "Vjl"))
    receipt = VJL.library_receipt_path(root, lean)
    mkpath(dirname(receipt))
    write(joinpath(root, "lean", "Vjl.lean"), "import Vjl.Version\n")
    checker = joinpath(root, "lean", "VjlCheck.lean")
    write(checker, "def main : IO Unit := IO.println \"first\"\n")
    version = joinpath(src, "Version.lean")
    write(version, "def releaseNumber := (1 : Nat)\n")
    sources = VJL.library_sources(root)
    firstbuild = VJL.compile_library(mkpath(joinpath(work, "first")), sources, sysroot)
    write(receipt, VJL.library_receipt(VJL.library_input(sources, lean), sources, firstbuild))
    installed_build = joinpath(mkpath(joinpath(root, ".lake")), "build")
    cp(firstbuild, installed_build)
    installed = joinpath(installed_build, "lib", "lean")
    cp(joinpath(installed, "Vjl", "Version.olean"), joinpath(installed, "Vjl", "Archived.olean"))
    warm_dir = mkpath(joinpath(work, "warm"))
    warm = VJL.private_library(warm_dir, lean; root)
    @assert warm.cached
    @assert warm.library == joinpath(warm_dir, "library", "lib", "lean")
    @assert readlines(warm.modules) == ["Vjl", "Vjl.Version"]
    @assert !ispath(joinpath(warm.library, "Vjl", "Archived.olean"))
    check_import(warm.library, sysroot, "import Vjl\nexample : releaseNumber = 1 := rfl\n", work)

    foreign = VJL.PinnedLean(sysroot, "different-native-target")
    @assert VJL.library_receipt_path(root, foreign) != receipt
    write(receipt, VJL.library_receipt(VJL.library_input(sources, foreign), sources, firstbuild))
    platform = VJL.private_library(mkpath(joinpath(work, "other-target-receipt")), lean; root)
    @assert !platform.cached
    unknown = VJL.private_library(mkpath(joinpath(work, "unknown-target")), VJL.PinnedLean(sysroot, nothing); root)
    @assert !unknown.cached
    write(receipt, VJL.library_receipt(VJL.library_input(sources, lean), sources, firstbuild))

    write(version, "def releaseNumber := (2 : Nat)\n")
    write(checker, "def main : IO Unit := IO.println \"second\"\n")
    current = VJL.private_library(mkpath(joinpath(work, "changed-source")), lean; root)
    @assert !current.cached
    check_import(current.library, sysroot, "import Vjl\nexample : releaseNumber = 2 := rfl\n", work)
    sources = VJL.library_sources(root)
    write(receipt, VJL.library_receipt(VJL.library_input(sources, lean), sources, dirname(dirname(current.library))))
    repaired = VJL.private_library(mkpath(joinpath(work, "stale-objects")), lean; root)
    @assert !repaired.cached
    check_import(repaired.library, sysroot, "import Vjl\nexample : releaseNumber = 2 := rfl\n", work)
    check_import(warm.library, sysroot, "import Vjl\nexample : releaseNumber = 1 := rfl\n", work)
    for (runtime, expected) in [(warm, "first"), (platform, "first"), (unknown, "first"), (current, "second"), (repaired, "second")]
        code, out = VJL.run_capture(addenv(`$(runtime.checker)`, "LD_LIBRARY_PATH" => joinpath(sysroot, "lib", "lean")))
        code == 0 && strip(out) == expected || error("incorrect checker image: $out")
    end
end

function main()
    ARGS in (String[], ["--record"]) || error("usage: julia --project=compiler test/lean_library.jl [--record]")
    @assert VJL.check_elaboration(0, "", "test") === nothing
    for (status, kind) in ((1, "rejected"), (124, "infrastructure-error"), (134, "infrastructure-error"), (137, "infrastructure-error"))
        failure = try
            VJL.check_elaboration(status, "compiler output", "test")
        catch exception
            exception
        end
        @assert failure isa VJL.Failure && failure.kind == kind && occursin("compiler output", failure.msg)
    end
    _, sysroot, lean = VJL.lean_environment(String[])
    mktempdir() do work
        wrong_revision(work)
        sources = VJL.library_sources(VJL.ROOT)
        objects = VJL.compile_library(work, sources, sysroot)
        receipt = VJL.library_receipt(VJL.library_input(sources, lean), sources, objects)
        path = VJL.library_receipt_path(VJL.ROOT, lean)
        if ARGS == ["--record"]
            isnothing(path) && error("cannot record a native receipt without a Lean target")
            mkpath(dirname(path))
            write(path, receipt)
        end
        if !isnothing(path) && isfile(path)
            read(path, String) == receipt || error("the committed $(lean.target) receipt differs from a clean source build")
            project = joinpath(VJL.ROOT, ".lake", "build")
            if isempty(ARGS) && isfile(VJL.library_artifact(project, "VjlCheck"))
                mismatch = VJL.copy_certified_library(joinpath(work, "release-check"), sources,
                    VJL.library_input(sources, lean), path, project)
                isnothing(mismatch) || error("the ordinary Lake build differs from the release receipt: $mismatch")
            end
            println(length(sources) - 1, " VJL modules and the checker match a clean build for ", lean.target)
        elseif lean.target == "x86_64-unknown-linux-gnu"
            error("missing release receipt $path")
        else
            println("source-only native build for ", something(lean.target, "an unknown Lean target"))
        end
        fixture(work, lean)
        println("pinned revision, native targets, stale artifacts and the project import list checked")
    end
end

if abspath(PROGRAM_FILE) == @__FILE__
    main()
end
