# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function lean_outcome(messages, line)
    line === nothing && return nothing
    list = get(messages, line, nothing)
    list === nothing && return Dict{String,Any}("ok" => false, "text" => "Lean printed nothing")
    for m in list
        get(m, "severity", "") == "error" && return Dict{String,Any}("ok" => false, "text" => first(split(string(m["data"]), '\n')))
    end
    return Dict{String,Any}("ok" => true, "text" => strip(string(first(list)["data"])))
end

function attach_lean!(result, messages, other)
    first_line = result["first_line"]
    for item in result["items"], row in item["rows"]
        lean = get(row, "lean", nothing)
        lean isa AbstractDict || continue
        if haskey(lean, "line")
            if messages === nothing
                lean["outcome"] = Dict{String,Any}("ok" => false, "text" => other)
            else
                lean["outcome"] = lean_outcome(messages, first_line + lean["line"] - 1)
            end
        end
        if haskey(row, "compare") && messages !== nothing
            row["comparison"] = lean_outcome(messages, first_line + row["compare"] - 1)
        end
    end
    return result
end

function julia_truth(j)
    j isa AbstractDict || return :unknown
    get(j, "ok", false) || return :undefined
    j["text"] == "true" && return :true
    j["text"] == "false" && return :false
    return :unknown
end

function lean_truth(text)
    text == "some true" && return :true
    text == "some false" && return :false
    text == "none" && return :undefined
    return :unknown
end

function classify!(row)
    julia = get(row, "julia", nothing)
    lean = get(row, "lean", nothing)
    outcome = lean isa AbstractDict ? get(lean, "outcome", nothing) : nothing
    status = "unknown"
    if row["label"] == "value"
        if outcome !== nothing && outcome["ok"]
            comparison = get(row, "comparison", nothing)
            if outcome["text"] == "none"
                status = julia isa AbstractDict && julia["ok"] ? "disagree" : "undefined"
            elseif comparison !== nothing && comparison["ok"] && comparison["text"] == "some true"
                status = "agree"
            elseif comparison !== nothing && comparison["ok"] && comparison["text"] == "some false"
                status = "disagree"
            elseif julia isa AbstractDict && !julia["ok"]
                status = "disagree"
            end
        end
    elseif startswith(row["label"], "requires") || startswith(row["label"], "ensures")
        j = julia_truth(julia)
        l = outcome !== nothing && outcome["ok"] ? lean_truth(outcome["text"]) : :unknown
        meaning = l === :unknown ? j : l
        status = l === :unknown || j === :unknown ? string(meaning) : l == j ? string(l) : "disagree"
        row["meaning"] = string(meaning)
    else
        status = julia isa AbstractDict && julia["ok"] ? "ok" : "throws"
    end
    row["status"] = status
    return row
end

function summarise!(item)
    foreach(classify!, item["rows"])
    rows = item["rows"]
    if item["mode"] == "contract"
        pre = [r for r in rows if startswith(r["label"], "requires")]
        post = [r for r in rows if startswith(r["label"], "ensures")]
        result = findfirst(r -> r["label"] == "result", rows)
        holds(r) = get(r, "meaning", "") == "true"
        precondition = all(holds, pre)
        failed = findfirst(r -> r["label"] in ("arguments", "call"), rows)
        verdict = if failed !== nothing
            rows[failed]["label"] == "call" ? "not run: no method of the function takes these arguments" : "not run: the arguments throw"
        elseif !precondition
            "precondition not met"
        elseif result !== nothing && rows[result]["status"] == "throws"
            "violated: throws on an input that meets @requires"
        elseif all(holds, post)
            "contract holds"
        elseif any(r -> get(r, "meaning", "") == "false", post)
            "violated: the result does not meet @ensures"
        else
            "undetermined"
        end
        item["verdict"] = verdict
        item["disagreement"] = any(r -> r["status"] == "disagree", rows)
    else
        row = rows[1]
        item["verdict"] = row["status"]
        item["disagreement"] = row["status"] == "disagree"
    end
    return item
end

function evaluate_expressions(s::Server, path::String, text::String, expressions)
    result = call_worker(s.worker, "evaluate", Dict{String,Any}("path" => path, "text" => text, "expressions" => expressions))
    if result["lean"] !== nothing
        messages, other = run_lean_json(result["lean"]; timeout = option(s, "evaluationTimeout", 120))
        attach_lean!(result, messages, other)
    end
    foreach(summarise!, result["items"])
    return result
end

lean_text(row) = (l = get(row, "lean", nothing); l isa AbstractDict ? (haskey(l, "outcome") ? l["outcome"]["text"] : get(l, "error", "—")) : "—")
julia_text(row) = (j = get(row, "julia", nothing); j isa AbstractDict ? j["text"] : "—")

const STATUS_MARK = Dict("agree" => "✓", "true" => "✓", "false" => "✗", "disagree" => "≠", "undefined" => "undefined",
                         "unknown" => "?", "ok" => "", "throws" => "throws")

function short_value(text, n = 40)
    t = replace(text, r"^some " => "")
    return length(t) > n ? first(t, n) * "…" : t
end

function inlay_label(item)
    rows = item["rows"]
    if item["mode"] == "contract"
        parts = String[]
        r = findfirst(r -> r["label"] == "result", rows)
        r === nothing || push!(parts, "→ " * short_value(julia_text(rows[r])))
        push!(parts, item["verdict"])
        item["disagreement"] && push!(parts, "Julia and Lean disagree")
        return join(parts, " · ")
    end
    row = rows[1]
    j = julia_text(row)
    st = row["status"]
    st == "agree" && return "→ " * short_value(j) * "  ✓ Julia = Lean"
    st == "undefined" && return "→ undefined (Julia: " * short_value(j) * ")"
    st == "disagree" && return "→ Julia " * short_value(j) * " ≠ Lean " * short_value(lean_text(row))
    return "→ " * short_value(j) * "  (Lean: " * short_value(lean_text(row)) * ")"
end

function markdown_report(item)
    io = IOBuffer()
    println(io, "**VJL evaluation** `", item["expression"], "`: ", item["verdict"])
    item["disagreement"] && println(io, "\n**Julia and the contract meaning disagree.**")
    println(io)
    println(io, "| | Julia | Lean (contract meaning) | |")
    println(io, "| --- | --- | --- | --- |")
    for row in item["rows"]
        label = haskey(row, "source") ? "$(row["label"]): `$(row["source"])`" : row["label"]
        cell(x) = replace(x, "|" => "\\|", "\n" => " ")
        println(io, "| ", cell(label), " | `", cell(julia_text(row)), "` | `", cell(lean_text(row)), "` | ",
                get(STATUS_MARK, row["status"], row["status"]), " |")
    end
    println(io, "\nJulia runs the program's own code with machine arithmetic. Lean evaluates the contract with ",
            "VJL's meaning of contracts: exact integers, `none` where the expression is undefined.")
    return String(take!(io))
end

evaluation_table(item) =
    [Dict{String,Any}("label" => row["label"], "source" => get(row, "source", nothing), "julia" => julia_text(row),
                      "lean" => lean_text(row), "status" => row["status"], "mark" => get(STATUS_MARK, row["status"], ""))
     for row in item["rows"]]

function plain_report(item)
    lines = ["$(item["expression"]): $(item["verdict"])"]
    item["disagreement"] && push!(lines, "Julia and the contract meaning disagree")
    for row in item["rows"]
        label = haskey(row, "source") ? "$(row["label"]) ($(row["source"]))" : row["label"]
        push!(lines, "  $label: Julia $(julia_text(row)); Lean $(lean_text(row))")
    end
    return join(lines, "\n")
end
