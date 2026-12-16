# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

const ROOT = normpath(joinpath(@__DIR__, ".."))
const VJL = joinpath(ROOT, "bin", "vjl")

const USAGE = """
usage: julia scripts/hyp_names.jl PROGRAM.jl PROOF.lean [--check] [--keep FILE | --reuse FILE]

Replaces the hypothesis fetches `have h : T := by with_reducible assumption` in a proof and
its local modules by the names VJL gives the hypotheses they find. It checks the proof once
with a probe in place of every `with_reducible assumption`, which records the hypothesis it
finds, and a linter, which records the hypothesis each identifier names, following it through
tactics that rebuild it under the same name. A fetch is deleted, and every use of `h` renamed,
when it finds a hypothesis with the same accessible name every time it runs; it is deleted
alone when nothing names `h`. A fetch in term or tactic position becomes the name. A fetch is
kept when it fails where it runs, since it then selects goals, when it finds an unnamed
hypothesis such as a branch condition and `h` is used, and when `h` occurs in a macro.
`have h := (by with_reducible assumption : T)` and `have h : T := (by with_reducible assumption)`
count as `have h : T := by with_reducible assumption`.

The probe and the linter append to the file in VJL_CASE_MAP, the one file `vjl check` lets
the sandboxed proof write. --check checks the rewritten proof with `vjl check`. --keep FILE
saves the records of the run; --reuse FILE rewrites the same sources from saved records
without running Lean. VJL_FETCH_REPORT=FILE writes one line per fetch: where it is, what it
finds, how often `h` is used, and what was done.
"""

const PROBE = raw"""
import Lean

open Lean Meta Elab Tactic Command

namespace VjlFetchProbe

def record [Monad m] [MonadEnv m] [MonadLiftT IO m] (kind : String) (lines : List String) : m Unit := do
  let some path ← (IO.getEnv "VJL_CASE_MAP" : IO _) | return
  let tag := s!"@fetch\t{(← getEnv).mainModule}\t{kind}\t"
  (IO.FS.withFile path .append fun h => lines.forM fun l => do h.putStr (tag ++ l ++ "\n"); h.flush : IO Unit)

def accessible (n : Name) : Bool := !n.isAnonymous && !n.hasMacroScopes && !n.isInternal

syntax (name := probe) "vjl_fetch_probe " num : tactic

@[tactic probe] def evalProbe : Tactic := fun stx => do
  let k := stx[1].isNatLit?.getD 0
  let g ← getMainGoal
  g.withContext do
    g.checkNotAssigned `assumption
    let found ← withReducible <| withAssignableSyntheticOpaque <| findLocalDeclWithType? (← g.getType)
    match found with
    | some fid =>
      let d ← fid.getDecl
      let shown := match (← getLCtx).findFromUserName? d.userName with
        | some d' => d'.fvarId == fid
        | none => false
      let same := (← instantiateMVars d.type) == (← instantiateMVars (← g.getType))
      record "probe" [s!"{k}\tok\t{fid.name}\t{d.userName}\t{accessible d.userName && shown}\t{same}"]
      withAssignableSyntheticOpaque <| g.assign (mkFVar fid)
      replaceMainGoal []
    | none =>
      record "probe" [s!"{k}\tfail\t\t\t\t"]
      throwTacticEx `assumption g

def step (ti : TacticInfo) (roots : Std.HashMap FVarId FVarId) : Std.HashMap FVarId FVarId := Id.run do
  let gone := ti.goalsBefore.filter (!ti.goalsAfter.contains ·)
  let born := ti.goalsAfter.filter (!ti.goalsBefore.contains ·)
  if gone.isEmpty || born.isEmpty then return roots
  let mut named : Std.HashMap Name (Option FVarId) := {}
  for g in gone do
    if let some d := ti.mctxBefore.findDecl? g then
      for ld in d.lctx do
        if let some r := roots[ld.fvarId]? then
          named := match named[ld.userName]? with
            | none => named.insert ld.userName (some r)
            | some (some r') => if r' == r then named else named.insert ld.userName none
            | some none => named
  if named.isEmpty then return roots
  let mut roots := roots
  for g in born do
    if let some d := ti.mctxAfter.findDecl? g then
      let mut kept : Std.HashSet Name := {}
      for ld in d.lctx do
        if roots.contains ld.fvarId then kept := kept.insert ld.userName
      for ld in d.lctx do
        if ld.isImplementationDetail || roots.contains ld.fvarId || kept.contains ld.userName then continue
        if let some (some r) := named[ld.userName]? then
          roots := roots.insert ld.fvarId r
  return roots

def refs : Linter where
  name := `VjlFetchProbe.refs
  run _ := do
    let some _ ← (IO.getEnv "VJL_CASE_MAP" : IO _) | return
    let fm ← getFileMap
    let trees ← getInfoTrees
    let mut roots : Std.HashMap FVarId FVarId := {}
    for t in trees do
      roots := t.foldInfo (init := roots) fun _ i acc =>
        match i with
        | .ofTermInfo ti =>
          match ti.isBinder, ti.expr.consumeMData with
          | true, .fvar f => if acc.contains f then acc else acc.insert f f
          | _, _ => acc
        | .ofTacticInfo ti => step ti acc
        | _ => acc
    let mut out : Array String := #[]
    for (f, r) in roots.toList do
      if f != r then out := out.push s!"L\t{f.name}\t{r.name}"
    for t in trees do
      out := t.foldInfo (init := out) fun _ i acc =>
        match i with
        | .ofTermInfo ti =>
          match ti.expr.consumeMData, ti.stx.getPos?, ti.stx.getTailPos? with
          | .fvar fid, some p, some e =>
            let a := fm.toPosition p
            let b := fm.toPosition e
            let n := match ti.lctx.find? fid with
              | some d => toString d.userName
              | none => ""
            acc.push s!"{if ti.isBinder then "B" else "R"}\t{fid.name}\t{a.line}\t{a.column}\t{b.line}\t{b.column}\t{n}"
          | _, _, _ => acc
        | _ => acc
    unless out.isEmpty do record "refs" out.toList

initialize do
  unless (← lintersRef.get).any (·.name == `VjlFetchProbe.refs) do addLinter refs

end VjlFetchProbe
"""

isident(c::Char) = isletter(c) || isdigit(c) || c in ('_', '\'', '!', '?') || ('₀' <= c <= 'ₜ') ||
    ('ᵢ' <= c <= 'ᵪ') || c == 'ℓ'

struct Site
    file::String
    id::Int
    kind::Symbol
    name::String
    namepos::Int
    span::UnitRange{Int}
    probe::UnitRange{Int}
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

function skipback(text, i)
    while i >= 1 && isspace(text[i])
        i = prevind(text, i)
    end
    return i
end

function skipfwd(text, i)
    while i <= ncodeunits(text) && isspace(text[i])
        i = nextind(text, i)
    end
    return i
end

function closing(text, open)
    depth = 0
    i = open
    while i <= ncodeunits(text)
        c = text[i]
        if c in ('(', '[', '{', '⟨')
            depth += 1
        elseif c in (')', ']', '}', '⟩')
            depth -= 1
            depth == 0 && return i
        end
        i = nextind(text, i)
    end
    return nothing
end

function opening(text, i)
    depth = 0
    while i >= 1
        c = text[i]
        if c in (')', ']', '}', '⟩')
            depth += 1
        elseif c in ('(', '[', '{', '⟨')
            depth == 0 && return i
            depth -= 1
        end
        i = prevind(text, i)
    end
    return nothing
end

function token_before(text, i, word)
    start = i - ncodeunits(word) + 1
    start >= 1 && isvalid(text, start) && text[start:i] == word || return nothing
    before = start == 1 ? ' ' : text[prevind(text, start)]
    isident(before) && return nothing
    return start
end

function have_start(text, assign; typed = true)
    head = text[1:prevind(text, assign)]
    for m in Iterators.reverse(collect(eachmatch(r"(?<![\p{L}\p{N}_'!?])have\s+", head)))
        rest = text[m.offset:prevind(text, assign)]
        n = match(typed ? r"^have\s+([^\s:()⟨⟩\[\]]+)\s*:\s*(.+?)\s*$"s : r"^have\s+([^\s:()⟨⟩\[\]]+)\s*(?::\s*(.+?))?\s*$"s, rest)
        n === nothing && return nothing
        typ = something(n.captures[2], "")
        count(==('('), typ) == count(==(')'), typ) && count(==('⟨'), typ) == count(==('⟩'), typ) &&
            count(==('['), typ) == count(==(']'), typ) || return nothing
        return m.offset, n.captures[1], m.offset + n.offsets[1] - 1
    end
    return nothing
end

function scan(file::String, text::String, first_id::Int)
    sites = Site[]
    id = first_id
    for m in eachmatch(r"with_reducible assumption", text)
        o = m.offset
        e = o + ncodeunits(m.match) - 1
        b = skipback(text, prevind(text, o))
        by = b >= 1 ? token_before(text, b, "by") : nothing
        kind = :tactic
        name = ""
        namepos = 0
        span = o:e
        if by !== nothing
            a = skipback(text, prevind(text, by))
            span = by:e
            kind = :term
            if a >= 2 && text[prevind(text, a)] == ':' && text[a] == '='
                h = have_start(text, prevind(text, a))
                if h === nothing
                    kind = :other
                else
                    kind = :have
                    span = h[1]:e
                    name = h[2]
                    namepos = h[3]
                end
            elseif a >= 1 && text[a] == '('
                after = skipfwd(text, nextind(text, e))
                close = closing(text, a)
                if close !== nothing && after <= ncodeunits(text) && (text[after] == ')' ||
                        (text[after] == ':' && nextind(text, after) <= ncodeunits(text) && text[nextind(text, after)] != '='))
                    kind = text[after] == ')' ? :term : :ascribed
                    span = a:close
                    p = skipback(text, prevind(text, a))
                    next = nextind(text, close)
                    while next <= ncodeunits(text) && text[next] in (' ', '\t')
                        next = nextind(text, next)
                    end
                    h = p >= 2 && text[p] == '=' && text[prevind(text, p)] == ':' &&
                        (next > ncodeunits(text) || text[next] in ('\n', ';', ')')) ?
                        have_start(text, prevind(text, p); typed = kind == :term) : nothing
                    if h !== nothing
                        kind = :have
                        span = h[1]:close
                        name = h[2]
                        namepos = h[3]
                    end
                end
            elseif a >= 1 && !(text[a] in ('(', ',', '⟨', '[', '=', '>', '|', '$'))
                kind = :shown
                open = opening(text, a)
                after = skipfwd(text, nextind(text, e))
                if open !== nothing && text[open] == '(' && startswith(text[nextind(text, open):end], "show ") &&
                        after <= ncodeunits(text) && text[after] == ')' && closing(text, open) == after
                    kind = :term
                    span = open:after
                end
            end
        end
        push!(sites, Site(file, id, kind, name, namepos, span, o:e))
        id += 1
    end
    return sites
end

line_starts(text) = [1; [i + 1 for i in findall(==('\n'), text)]]

function offset(text, starts, line, col)
    line > length(starts) && return nothing
    i = starts[line]
    for _ in 1:col
        i > ncodeunits(text) && return nothing
        text[i] == '\n' && return nothing
        i = nextind(text, i)
    end
    return i
end

function instrument(dir, root, files, texts, sites_of)
    for file in files
        rel = relpath(file, dirname(files[1]))
        target = joinpath(dir, rel)
        mkpath(dirname(target))
        text = texts[file]
        sites = sites_of[file]
        if !isempty(sites)
            buf = IOBuffer()
            pos = 1
            for s in sort(sites; by = s -> first(s.probe))
                print(buf, text[pos:prevind(text, first(s.probe))])
                print(buf, rpad("vjl_fetch_probe $(s.id)", length(s.probe)))
                pos = nextind(text, last(s.probe))
            end
            print(buf, text[pos:end])
            text = String(take!(buf))
            lines = split(text, '\n'; keepempty = true)
            k = findlast(l -> startswith(l, "import "), lines)
            k === nothing && error("$file has no import")
            lines[k] *= " import $root.VjlFetchProbe set_option Elab.async false"
            text = join(lines, '\n')
        end
        write(target, text)
    end
    probe = joinpath(dir, root, "VjlFetchProbe.lean")
    isfile(probe) && error("$probe exists")
    mkpath(dirname(probe))
    write(probe, PROBE)
end

function module_file(proof, mod)
    mod == "Proof" && return proof
    return joinpath(dirname(proof), split(mod, '.')...) * ".lean"
end

function records(path, proof, files, kind)
    out = Dict{String,Vector{Vector{String}}}()
    isfile(path) || return out
    width = Dict("probe" => 6, "B" => 7, "R" => 7, "L" => 3)
    for line in eachline(path)
        startswith(line, "@fetch\t") || continue
        fields = split(line, '\t')
        length(fields) >= 4 && fields[3] == kind || continue
        get(width, kind == "probe" ? kind : fields[4], 0) == length(fields) - 3 || continue
        any(f -> occursin("@fetch", f), fields[2:end]) && continue
        file = module_file(proof, fields[2])
        file in files || continue
        push!(get!(out, file, Vector{String}[]), fields[4:end])
    end
    return out
end

const GONE = '\x01'

function settle(text)
    text = replace(text, Regex("$(GONE)[ \\t]*;[ \\t]*") => "$(GONE)")
    text = replace(text, Regex("[ \\t]*;[ \\t]*$(GONE)") => "$(GONE)")
    lines = split(text, '\n'; keepempty = true)
    out = String[]
    i = 1
    while i <= length(lines)
        line = String(lines[i])
        i += 1
        if !(GONE in line)
            push!(out, line)
            continue
        end
        stripped = replace(line, string(GONE) => "")
        if isempty(strip(stripped))
            continue
        end
        m = match(Regex("^(.*?)$(GONE)+\\s*\$"), line)
        if m !== nothing && (endswith(rstrip(m.captures[1]), "(") || endswith(rstrip(m.captures[1]), "·")) &&
                i <= length(lines)
            lines[i] = m.captures[1] * lstrip(lines[i])
            continue
        end
        m = match(Regex("^\\s*$(GONE)+(\\).*)\$"), line)
        if m !== nothing && !isempty(out)
            out[end] = rstrip(out[end]) * m.captures[1]
            continue
        end
        push!(out, stripped)
    end
    return join(out, '\n')
end

function apply(text, edits)
    sort!(edits; by = e -> (first(e[1]), last(e[1])))
    buf = IOBuffer()
    last_end = 0
    for (r, s) in edits
        first(r) > last_end || error("overlapping edits at $r")
        print(buf, text[nextind(text, last_end):prevind(text, first(r))])
        print(buf, s)
        last_end = last(r)
    end
    print(buf, text[nextind(text, last_end):end])
    return String(take!(buf))
end

function tidy(text)
    while true
        t = replace(text, r"\n[ \t]*(?:(?:all_goals|any_goals)[ \t]+)?(?:try[ \t]*)?\([ \t\n]*\)" => "")
        lines = split(t, '\n'; keepempty = true)
        keep = trues(length(lines))
        for (i, l) in enumerate(lines)
            m = match(r"^(\s*)(?:all_goals|any_goals)(?:\s+try)?\s*$", l)
            m === nothing && continue
            j = findnext(k -> !isempty(strip(lines[k])), eachindex(lines), i + 1)
            ind = length(m.captures[1])
            (j === nothing || length(lines[j]) - length(lstrip(lines[j])) <= ind) && (keep[i] = false)
        end
        t = join(lines[keep], '\n')
        t == text && return t
        text = t
    end
end

function uses_at(text, starts, row)
    a = offset(text, starts, parse(Int, row[3]), parse(Int, row[4]))
    a === nothing && return nothing
    name = length(row) >= 7 ? row[7] : ""
    isempty(name) && return nothing
    stop = a + ncodeunits(name) - 1
    stop <= ncodeunits(text) && isvalid(text, stop) && text[a:stop] == name || return nothing
    stop == ncodeunits(text) || !isident(text[nextind(text, stop)]) || return nothing
    return a
end

function rewrite(sites, sites_of, files, texts, recs, proof)
    runs = Dict{Int,Vector{Vector{String}}}()
    for (_, rows) in records(recs, proof, files, "probe"), row in rows
        push!(get!(runs, parse(Int, row[1]), Vector{String}[]), row)
    end
    have_at = Dict{Tuple{String,Int},Int}()
    for s in values(sites)
        s.kind == :have && (have_at[(s.file, s.namepos)] = s.id)
    end
    binders = Dict{Tuple{String,String},Int}()
    uses = Dict{Tuple{String,Int},Set{Tuple{String,String}}}()
    used_as = Dict{Tuple{String,Int},String}()
    lineage = Dict{Tuple{String,String},String}()
    refs = records(recs, proof, files, "refs")
    for (file, rows) in refs, row in rows
        row[1] == "L" && (lineage[(file, row[2])] = row[3])
    end
    rootof(file, fv) = (file, get(lineage, (file, fv), fv))
    for (file, rows) in refs
        text = texts[file]
        starts = line_starts(text)
        for row in rows
            if row[1] == "B"
                a = offset(text, starts, parse(Int, row[3]), parse(Int, row[4]))
                k = a === nothing ? nothing : get(have_at, (file, a), nothing)
                k === nothing || (binders[(file, row[2])] = k)
            elseif row[1] == "R"
                a = uses_at(text, starts, row)
                a === nothing && continue
                push!(get!(uses, (file, a), Set{Tuple{String,String}}()), rootof(file, row[2]))
                used_as[(file, a)] = row[7]
            end
        end
    end
    used = Dict{Int,Int}()
    renamed_use = Set{Int}()
    for (pos, fvs) in uses, fv in fvs
        j = get(binders, fv, nothing)
        j === nothing && continue
        used[j] = get(used, j, 0) + 1
        used_as[pos] == sites[j].name || push!(renamed_use, j)
    end
    bound = Set(values(binders))
    in_macros = Set{Tuple{String,String}}()
    for f in files, m in eachmatch(r"(?m)^(?:macro|macro_rules|elab|syntax)\b.*(?:\n[ \t]+.*)*", texts[f])
        key = match(r"\"([^\"]+)\"", m.match)
        users = key === nothing ? files : filter(g -> occursin(key.captures[1], texts[g]), files)
        for t in eachmatch(r"[\p{L}_][\p{L}\p{N}_'!?₀-₉]*", m.match), g in users
            push!(in_macros, (g, t.match))
        end
    end
    reason = Dict{Int,String}()
    alive = Dict{Int,Bool}()
    for (k, s) in sites
        rs = get(runs, k, Vector{String}[])
        why = isempty(rs) ? "never runs" : any(r -> r[2] != "ok", rs) ? "fails where it runs" :
            s.kind == :other ? "unsupported form" : s.kind == :have && !(k in bound) ? "no binder found" :
            k in renamed_use ? "used under another name" : s.kind == :have && (s.file, s.name) in in_macros ? "named in a macro" : ""
        alive[k] = isempty(why)
        isempty(why) || (reason[k] = why)
    end
    memo = Dict{Int,Union{Nothing,String}}()
    function target(k, seen = Set{Int}())
        haskey(memo, k) && return memo[k]
        k in seen && return nothing
        push!(seen, k)
        names = Set{String}()
        for r in runs[k]
            j = get(binders, rootof(sites[k].file, r[3]), nothing)
            if j !== nothing && alive[j]
                t = target(j, seen)
                t === nothing && return (memo[k] = nothing)
                push!(names, t)
            else
                r[5] == "true" || return (memo[k] = nothing)
                push!(names, r[4])
            end
        end
        return (memo[k] = length(names) == 1 ? only(names) : nothing)
    end
    while true
        empty!(memo)
        changed = false
        for k in sort(collect(keys(sites)))
            alive[k] || continue
            target(k) === nothing || continue
            sites[k].kind == :have && get(used, k, 0) == 0 && continue
            alive[k] = false
            names = unique(r[4] for r in runs[k])
            reason[k] = length(names) > 1 ? "finds hypotheses with different names" : "finds an unnamed or hidden hypothesis"
            changed = true
        end
        changed && continue
        for (_, fvs) in uses
            news = Set{Union{Nothing,String}}()
            involved = Int[]
            for fv in fvs
                j = get(binders, fv, nothing)
                if j !== nothing && alive[j]
                    push!(news, target(j))
                    push!(involved, j)
                else
                    push!(news, nothing)
                end
            end
            length(news) > 1 || continue
            for j in involved
                alive[j] || continue
                alive[j] = false
                reason[j] = "a use also refers to another binder"
                changed = true
            end
        end
        changed || break
    end
    edits = Dict(f => Tuple{UnitRange{Int},String}[] for f in files)
    removed = Dict(f => UnitRange{Int}[] for f in files)
    for (k, s) in sites
        alive[k] || continue
        t = target(k)
        text = s.kind == :have ? string(GONE) : s.kind == :tactic ? "exact $t" : s.kind == :shown ? "from $t" : t
        push!(edits[s.file], (s.span, text))
        push!(removed[s.file], s.span)
    end
    renamed = 0
    for ((file, a), fvs) in uses
        j = get(binders, first(fvs), nothing)
        (j === nothing || !alive[j]) && continue
        any(r -> a in r, removed[file]) && continue
        name = used_as[(file, a)]
        push!(edits[file], (a:(a + ncodeunits(name) - 1), target(j)))
        renamed += 1
    end
    for f in files
        isempty(edits[f]) && continue
        write(f, tidy(settle(apply(texts[f], edits[f]))))
    end
    println(count(k -> alive[k], keys(sites)), " of ", length(sites), " fetches replaced, ", renamed, " uses renamed")
    tally = Dict{String,Int}()
    for (k, r) in reason
        tally[r] = get(tally, r, 0) + 1
    end
    for (r, n) in sort(collect(tally); by = last, rev = true)
        println("  kept ", n, ": ", r)
    end
    for f in files
        n = count(s -> !alive[s.id], sites_of[f])
        n == 0 || println("  ", relpath(f, ROOT), ": ", n, " kept")
    end
    if haskey(ENV, "VJL_FETCH_REPORT")
        open(ENV["VJL_FETCH_REPORT"], "w") do io
            for k in sort(collect(keys(sites)))
                s = sites[k]
                text = texts[s.file]
                line = count(==('\n'), text[1:first(s.span)]) + 1
                rs = get(runs, k, Vector{String}[])
                found = join(unique(r[4] for r in rs), ",")
                same = all(r -> length(r) >= 6 && r[6] == "true", rs)
                println(io, join([relpath(s.file, ROOT) * ":" * string(line), s.kind, s.name, length(rs), found,
                    same, get(used, k, 0), alive[k] ? "replaced" : reason[k]], '\t'))
            end
        end
    end
end

function run_probes(program, proof, root, files, texts, sites_of, recs)
    mktempdir() do dir
        instrument(dir, root, files, texts, sites_of)
        out = IOBuffer()
        cmd = addenv(`$VJL check $program $(joinpath(dir, basename(proof)))`, "VJL_CASE_MAP" => recs,
            "VJL_TIMEOUT" => get(ENV, "VJL_TIMEOUT", "3600"))
        proc = run(pipeline(ignorestatus(cmd); stdout = out, stderr = out))
        success(proc) && return true
        println(String(take!(out)))
        println(stderr, "the instrumented proof does not check; nothing rewritten")
        return false
    end
end

function main(args)
    check = "--check" in args
    keep = nothing
    reuse = nothing
    rest = String[]
    i = 1
    while i <= length(args)
        if args[i] in ("--keep", "--reuse") && i < length(args)
            args[i] == "--keep" ? (keep = abspath(args[i + 1])) : (reuse = abspath(args[i + 1]))
            i += 1
        elseif args[i] != "--check"
            push!(rest, args[i])
        end
        i += 1
    end
    if !(length(rest) == 2 && endswith(rest[1], ".jl") && endswith(rest[2], ".lean"))
        print(stderr, USAGE)
        return 2
    end
    program, proof = abspath(rest[1]), abspath(rest[2])
    root = splitext(basename(proof))[1]
    files = proof_files(proof)
    texts = Dict(f => read(f, String) for f in files)
    sites_of = Dict{String,Vector{Site}}()
    next_id = 1
    for f in files
        sites_of[f] = scan(f, texts[f], next_id)
        next_id += length(sites_of[f])
    end
    sites = Dict(s.id => s for f in files for s in sites_of[f])
    println(length(sites), " fetches in ", count(f -> !isempty(sites_of[f]), files), " files")
    isempty(sites) && return 0
    if reuse !== nothing
        rewrite(sites, sites_of, files, texts, reuse, proof)
    else
        ok = mktempdir() do dir
            recs = joinpath(dir, "records.tsv")
            run_probes(program, proof, root, files, texts, sites_of, recs) || return false
            keep === nothing || cp(recs, keep; force = true)
            rewrite(sites, sites_of, files, texts, recs, proof)
            return true
        end
        ok || return 1
    end
    if check
        out = IOBuffer()
        proc = run(pipeline(ignorestatus(`$VJL check $program $proof`); stdout = out, stderr = out))
        print(String(take!(out)))
        return success(proc) ? 0 : 1
    end
    return 0
end

exit(main(ARGS))
