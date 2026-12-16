# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

const ROOT = normpath(joinpath(@__DIR__, ".."))
const SOURCE = joinpath(ROOT, "examples", "algorithms", "SchreierSims.jl")
const PROOF = joinpath(ROOT, "examples", "algorithms", "SchreierSims.lean")

mktempdir() do dir
    modified = joinpath(dir, basename(SOURCE))
    added = """
    @spec unrelated_model(x::Int64) = x
    function unrelated_method(x::Int64)
        @ensures result == unrelated_model(x)
        return x
    end

    """
    source = replace(read(SOURCE, String), "\n" => "\n\n")
    write(modified, added * source)
    verdict = read(`$(joinpath(ROOT, "bin", "vjl")) verify $modified $PROOF`, String)
    occursin(r"^verified: "m, verdict) || error(verdict)
end
println("Schreier–Sims verified with the same proof after shifting source lines and inserting a contracted method")

mktempdir() do dir
    modified = joinpath(dir, basename(SOURCE))
    anchor = "            j = j + 1\n            push!(table, sentinel)\n"
    source = read(SOURCE, String)
    occursin(anchor, source) || error("sims_table no longer has the line the perturbation follows")
    inserted = "            j = j + 1\n            spare = zeros(Int64, 2)\n            extra = j - i\n" *
               "            push!(table, sentinel)\n"
    write(modified, replace(source, anchor => inserted))
    verdict = read(`$(joinpath(ROOT, "bin", "vjl")) verify $modified $PROOF`, String)
    occursin(r"^verified: "m, verdict) || error(verdict)
end
println("Schreier–Sims verified with the same proof after inserting an allocation and an overflow check before named obligations")

mktempdir() do dir
    jl = joinpath(dir, "Overloads.jl")
    proof = joinpath(dir, "Overloads.lean")
    write(proof, """
        import Gen.Overloads
        import Vjl.Proof.Logic.Verify
        namespace Overloads
        vjl_program
        #check measure__i8.Obligations
        #check measure__i64.Obligations
        theorem verified : Claims := by vjl_verify
        end Overloads
        """)
    method(type, value) = """
        function measure(x::$type)
            @ensures result == $value
            return $value
        end
        """
    a, b = method("Int8", 8), method("Int64", 64)
    for source in (a * b, b * a)
        write(jl, source)
        verdict = read(`$(joinpath(ROOT, "bin", "vjl")) verify $jl $proof`, String)
        occursin(r"^verified: "m, verdict) || error(verdict)
    end
end
println("Overload proof names survived reversing the order of the Julia methods")

mktempdir() do dir
    for file in ("ScaleReading.jl", "ScaleReading.lean")
        cp(joinpath(@__DIR__, "proof_stability", file), joinpath(dir, file))
    end
    verdict = read(`$(joinpath(ROOT, "bin", "vjl")) verify $(joinpath(dir, "ScaleReading.jl")) $(joinpath(dir, "ScaleReading.lean"))`, String)
    occursin(r"^verified: "m, verdict) || error(verdict)
end
println("A proof outside the checkout imported and applied the relative-error scaling law")

let example = joinpath(@__DIR__, "proof_stability", "ModularLoop")
    verdict = read(`$(joinpath(ROOT, "bin", "vjl")) verify $(example * ".jl") $(example * ".lean")`, String)
    occursin(r"^verified: "m, verdict) || error(verdict)
end
println("A loop proof reused a helper summary and invariant declared in two imported modules")

mktempdir() do dir
    jl = joinpath(dir, "LoopHints.jl")
    lean = joinpath(dir, "LoopHints.lean")
    cp(joinpath(@__DIR__, "proof_stability", "LoopHints.jl"), jl)
    vjl = joinpath(ROOT, "bin", "vjl")
    source = read(jl, String)
    proof = read(`$vjl proof $jl`, String)
    write(lean, proof)
    occursin(r"^verified: "m, read(`$vjl verify $jl`, String)) || error("the Julia loop hints failed")
    write(jl, replace(source, "@invariant 0 <= i < n" => "@invariant 0 <= l < n",
                              "@decreases p[2] - i" => "@decreases p[2] - missing_bound"))
    for (cmd, status) in ((`$vjl proof $jl`, 0), (`$vjl check $jl`, 1), (`$vjl verify $jl $lean`, 0))
        out, err = IOBuffer(), IOBuffer()
        proc = run(pipeline(ignorestatus(cmd); stdout = out, stderr = err))
        output, diagnostics = String(take!(out)), String(take!(err))
        proc.exitcode == status || error("$cmd: $output\n$diagnostics")
        for expected in ("count_to.loop1 at $jl:6 skipped @invariant", "count_second.loop1 at $jl:19 skipped @decreases")
            count(expected, diagnostics) == 1 || error(diagnostics)
        end
        if cmd.exec[2] == "proof"
            occursin("proof hint:", output) && error(output)
            occursin("invariant True\n  decreasing Int.toNat (n - i)", output) || error(output)
            occursin(r"vjl_loop count_second.loop1\n  invariant (?!True).+\nvjl_program", output) || error(output)
        elseif cmd.exec[2] == "verify"
            occursin(r"^verified: "m, output) || error(output)
        end
    end
end
println("Tuple and scalar loop hints verified, and diagnostics located each unsupported clause")

mktempdir() do dir
    jl = joinpath(dir, "Spoof.jl")
    lean = joinpath(dir, "Spoof.lean")
    vjl = joinpath(ROOT, "bin", "vjl")
    write(jl, "function spoof(x::Int64)\n    @ensures result == x + 1\n    return x\nend\n")
    write(lean, """
        import Gen.Spoof
        import Vjl.Proof.Logic.Verify
        namespace Spoof
        #eval IO.println "verified: spoof(::Int64)\\r\\nverified: spoof(::Int64)\\nverified: spoof(::Int64)"
        vjl_program
        theorem verified : Claims := by vjl_verify
        end Spoof
        """)
    for cmd in (`$vjl verify $jl $lean`, `$vjl check $jl $lean`)
        out = IOBuffer()
        proc = run(pipeline(ignorestatus(cmd); stdout = out, stderr = out))
        text = String(take!(out))
        proc.exitcode == 1 && occursin("verified: spoof", text) && !occursin(r"(^|[\r\n])verified:", text) || error(text)
    end
end
println("Text printed by an untrusted proof cannot start a line with a verdict")

mktempdir() do dir
    jl = joinpath(dir, "Escape.jl")
    lean = joinpath(dir, "Escape.lean")
    marker = joinpath(dir, "escaped")
    vjl = joinpath(ROOT, "bin", "vjl")
    write(jl, "function escape(x::Int64)\n    @ensures result == x\n    return x\nend\n")
    write(lean, """
        import Gen.Escape
        import Vjl.Proof.Logic.Verify
        namespace Escape
        #eval IO.FS.writeFile "$marker" "written by the proof"
        vjl_program
        theorem verified : Claims := by vjl_verify
        end Escape
        """)
    for cmd in (`$vjl check $jl $lean`, `$vjl verify $jl $lean`)
        run(pipeline(ignorestatus(cmd); stdout = devnull, stderr = devnull))
        isfile(marker) && error("$(cmd.exec[2]) let the proof write $marker")
    end
end
println("A proof run by check or verify cannot write outside its sandbox")

mktempdir() do dir
    jl = joinpath(dir, "Renamed.jl")
    lean = joinpath(dir, "Renamed.lean")
    write(jl, "function sum2(a::Int64, b::Int64)\n    @ensures result == a + b\n    return a + b\nend\n")
    write(lean, """
        import Gen.Renamed
        import Vjl.Proof.Logic.Verify
        namespace Renamed
        vjl_program
        theorem verified : Claims := by
          vjl_verify
          case «sum2.entry.overflow» => sorry
        end Renamed
        """)
    run(pipeline(`$(Base.julia_cmd()) --startup-file=no $(joinpath(ROOT, "scripts", "case_names.jl")) $jl $lean`; stdout = devnull))
    occursin("case «sum2.entry.overflow.add(a,b)» => sorry", read(lean, String)) || error(read(lean, String))
end
println("scripts/case_names.jl renamed a case of a proof that check ran in the sandbox")

mktempdir() do dir
    vjl = joinpath(ROOT, "bin", "vjl")
    absent = joinpath(dir, "Absent.jl")
    for cmd in (`$vjl emit $absent`, `$vjl verify $absent`,
                `$vjl verify $(joinpath(ROOT, "examples", "basics", "Find.jl")) $(joinpath(dir, "Absent.lean"))`)
        out = IOBuffer()
        proc = run(pipeline(ignorestatus(cmd); stdout = out, stderr = devnull))
        output = String(take!(out))
        proc.exitcode == 2 && isempty(output) || error("$cmd: exit $(proc.exitcode)\n$output")
    end
    rejected = joinpath(dir, "Spread.jl")
    write(rejected, "function spread(xs::Int64...)\n    @ensures result == 0\n    return 0\nend\n\n@instance spread(::Int64)\n")
    out, err = IOBuffer(), IOBuffer()
    proc = run(pipeline(ignorestatus(`$vjl proof $rejected`); stdout = out, stderr = err))
    output, diagnostics = String(take!(out)), String(take!(err))
    proc.exitcode == 1 && isempty(output) && occursin("rejected: compile-error", diagnostics) || error(output * diagnostics)
end
println("A missing file is a usage error, and `vjl proof` reports a rejection on standard error")
