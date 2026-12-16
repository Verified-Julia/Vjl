# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

const ROOT = normpath(joinpath(@__DIR__, ".."))
const VJL = joinpath(ROOT, "bin", "vjl")

const USAGE = """
usage: julia scripts/case_names.jl PROGRAM.jl PROOF.lean   rename the cases of a proof and its local modules
       julia scripts/case_names.jl TACTICS.lean            rename the cases of a file run with `lake env lean`

Runs the proof with VJL_CASE_MAP set, so that every `case` that selects a goal by its
position-numbered name records the goal's site name, then rewrites those `case` names.
"""

function recorded(cmd::Cmd)
    mktempdir() do dir
        map = joinpath(dir, "cases.tsv")
        out = IOBuffer()
        run(pipeline(ignorestatus(addenv(cmd, "VJL_CASE_MAP" => map)); stdout = out, stderr = out))
        names = Dict{String,String}()
        ambiguous = Set{String}()
        isfile(map) || return names, String(take!(out))
        for line in eachline(map)
            old, new = split(line, '\t'; limit = 2)
            get(names, old, new) == new || push!(ambiguous, old)
            names[old] = new
        end
        for old in ambiguous
            println(stderr, "case «$old» selected different goals; left unchanged")
            delete!(names, old)
        end
        return names, String(take!(out))
    end
end

function rename(file::String, names::Dict{String,String})
    text = read(file, String)
    lines = split(text, '\n'; keepempty = true)
    changed = 0
    doc = false
    open_case = false
    for (i, line) in enumerate(lines)
        if doc
            doc = !occursin("-/", line)
            continue
        elseif occursin(r"^\s*/--", line)
            doc = !occursin("-/", line)
            continue
        end
        open_case = open_case || occursin(r"^\s*case\??\s", line)
        open_case || continue
        open_case = !occursin("=>", line)
        lines[i] = replace(line, r"«([^»]*)»" => function (m)
            old = m[3:prevind(m, lastindex(m))]
            haskey(names, old) || return m
            changed += 1
            return "«" * names[old] * "»"
        end)
    end
    changed == 0 || write(file, join(lines, '\n'))
    return changed
end

function proof_files(proof::String)
    files = [proof]
    local_dir = splitext(proof)[1]
    if isdir(local_dir)
        for (dir, _, entries) in walkdir(local_dir), entry in entries
            endswith(entry, ".lean") && push!(files, joinpath(dir, entry))
        end
    end
    return files
end

function main(args)
    if length(args) == 2 && endswith(args[1], ".jl") && endswith(args[2], ".lean")
        names, out = recorded(`$VJL check $(args[1]) $(args[2])`)
        files = proof_files(abspath(args[2]))
    elseif length(args) == 1 && endswith(args[1], ".lean")
        names, out = recorded(Cmd(`lake env lean $(abspath(args[1]))`; dir = ROOT))
        files = [abspath(args[1])]
    else
        print(stderr, USAGE)
        return 2
    end
    total = 0
    for file in files
        n = rename(file, names)
        n == 0 || println(relpath(file, ROOT), ": ", n, " case names")
        total += n
    end
    println(length(names), " recorded, ", total, " renamed")
    total == 0 && isempty(names) && occursin("error", out) && println(out)
    return 0
end

exit(main(ARGS))
