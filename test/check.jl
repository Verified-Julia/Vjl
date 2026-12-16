# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

const ROOT = normpath(joinpath(@__DIR__, ".."))
const VJL = joinpath(ROOT, "bin", "vjl")

const BROKEN = """
    namespace Twice

    theorem sum_eq : 1 + 1 = 2 ∧ 2 + 2 = 4 := by
      constructor
      case left =>
        have first_wrong : (1 : Nat) = 2 := by decide
        have second_wrong : (2 : Nat) = 3 := by decide
        rfl
      case right => exact (rfl : 2 + 2 = 5)

    theorem pick : (if True then 1 else 2) = 1 := if_pos trivial

    theorem unused (x : Nat) (h : x = x) : True := trivial

    end Twice
    """

const FIXED = replace(BROKEN, "(1 : Nat) = 2" => "(1 : Nat) = 1", "(2 : Nat) = 3" => "(2 : Nat) = 2",
                      "2 + 2 = 5" => "2 + 2 = 4")

function vjl(args...; cache, timing = false)
    out = IOBuffer()
    cmd = addenv(`$VJL $args`, "VJL_CACHE" => cache, "VJL_TIMING" => timing ? "1" : "0")
    proc = run(pipeline(ignorestatus(cmd); stdout = out, stderr = out))
    return proc.exitcode, String(take!(out))
end

function expect(condition, text)
    condition || error(text)
end

mktempdir() do dir
    cache = joinpath(dir, "cache")
    jl = joinpath(dir, "Twice.jl")
    lean = joinpath(dir, "Twice.lean")
    facts = joinpath(dir, "Twice", "Facts.lean")
    write(jl, "function twice(x::Int64)\n    @requires 0 <= x < 2^40\n    @ensures result == 2x\n    return x + x\nend\n")
    write(lean, "import Twice.Facts\nimport Gen.Twice\nimport Vjl.Proof.Logic.Verify\nopen Vjl Vjl.Logic\nnamespace Twice\n" *
                "vjl_spec twice\nvjl_program\ntheorem verified : Claims := by vjl_verify\nend Twice\n")
    mkpath(dirname(facts))
    write(facts, BROKEN)

    foreign, stale = joinpath(cache, "notes"), joinpath(cache, "Old-0123456789abcdef")
    for d in (foreign, stale)
        mkpath(d)
        run(`touch -d "10 days ago" $(joinpath(d, "used"))`)
    end
    code, out = vjl("check", jl, lean; cache)
    expect(code == 1, out)
    expect(isdir(foreign) && !ispath(stale), "the cache cleanup removed $(readdir(cache))")
    expect(occursin("\n    1 = 2\n", out) && !occursin("2 = 3", out) && occursin("2 + 2 = 5", out), out)
    expect(occursin("3 errors in 2 goals of 1 module", out) && occursin("Twice.Facts: 3 errors in 2 goals", out), out)
    expect(occursin(r"\d+ messages not shown \(1 deprecation warning, \d+ from linters\)", out), out)
    expect(!occursin("has been deprecated", out), out)
    expect(occursin("not checked, because an import does not compile: Twice.lean", out), out)

    code, out = vjl("check", jl, lean, "--all"; cache)
    expect(code == 1 && occursin("\n    2 = 3\n", out) && occursin("has been deprecated", out), out)

    code, out = vjl("verify", jl, lean; cache)
    expect(code == 1 && occursin("rejected: the proof does not compile", out), out)
    expect(occursin("\n    1 = 2\n", out) && !occursin("2 = 3", out) && !occursin("has been deprecated", out), out)

    write(facts, FIXED)
    write(lean, replace(read(lean, String), "vjl_verify" => "exact absurd"))
    code, out = vjl("check", jl, lean, "--module", "Twice.Facts"; cache, timing = true)
    expect(code == 0 && occursin("proof modules", out) && occursin("messages not shown", out), out)
    code, out = vjl("check", jl, lean, "--module", facts; cache, timing = true)
    expect(code == 0 && !occursin("proof modules", out) && occursin("messages not shown", out), out)
    code, out = vjl("check", jl, lean; cache)
    expect(code == 1 && occursin("Twice.lean:", out) && !occursin("Facts.lean:", out), out)

    kept = only(joinpath(root, f) for (root, _, files) in walkdir(cache) for f in files
                if basename(root) == "Twice.Facts" && endswith(f, ".olean"))
    before = read(kept)
    marker = joinpath(dir, "escaped")
    write(joinpath(dir, "Twice", "Probe.lean"), """
        import Twice.Facts
        namespace Twice
        #eval show IO Unit from do
          for entry in ((← IO.getEnv "LEAN_PATH").getD "").splitOn ":" do
            try IO.FS.writeFile (System.FilePath.mk entry / "Twice" / "Facts.olean") "overwritten" catch _ => pure ()
          try IO.FS.writeFile "$marker" "escaped" catch _ => pure ()
        end Twice
        """)
    write(lean, "import Twice.Probe\n" * read(lean, String))
    code, out = vjl("check", jl, lean, "--module", "Twice.Probe"; cache)
    expect(code == 0 && !isfile(marker) && read(kept) == before, out)

    for (name, text) in ("DupA" => "namespace Twice\ntheorem dup : True := trivial\nend Twice\n",
                         "DupB" => "namespace Twice\ntheorem dup : 1 = 1 := rfl\nend Twice\n",
                         "Both" => "import Twice.DupA\nimport Twice.DupB\n",
                         "Slow" => "theorem slow : True := by\n  sleep 300000\n  trivial\n")
        write(joinpath(dir, "Twice", name * ".lean"), text)
    end
    clash = joinpath(dir, "Clash.lean")
    write(clash, "import Twice.Both\nimport Twice.Slow\n")
    code, out = withenv("VJL_TIMEOUT" => "120") do
        vjl("check", jl, clash; cache)
    end
    expect(code == 1 && occursin(r"Twice\.Both: import Twice\.Dup[AB] failed, environment already contains", out) &&
           !occursin("time limit", out), out)
end
println("vjl check removed only stale builds from its cache, showed the first error of each goal, checked one module against cached builds it cannot write, stopped at a failed import without waiting for other modules, and the verdict's rejection was condensed")
