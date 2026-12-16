# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

struct DocEntry
    signature::String
    text::String
    section::String
end

struct Documentation
    entries::Dict{String,Vector{DocEntry}}
    kinds::Dict{String,String}
end

function table_rows(lines, header)
    rows = Tuple{String,String}[]
    k = findfirst(l -> startswith(l, header), lines)
    k === nothing && return rows
    for line in lines[k+2:end]
        startswith(line, "|") || break
        cells = split_cells(line)
        length(cells) >= 2 && push!(rows, (cells[1], join(cells[2:end], " | ")))
    end
    return rows
end

function split_cells(line)
    cells = String[]
    io = IOBuffer()
    quoted = false
    escaped = false
    for c in strip(line)[2:end]
        if escaped
            print(io, c)
            escaped = false
        elseif c == '\\'
            escaped = true
        elseif c == '`'
            quoted = !quoted
            print(io, c)
        elseif c == '|' && !quoted
            push!(cells, strip(String(take!(io))))
        else
            print(io, c)
        end
    end
    return cells
end

function code_spans(cell)
    return [String(m[1]) for m in eachmatch(r"`([^`]+)`", cell)]
end

function doc_key(signature)
    m = match(r"^([@#]?[\p{L}_][\p{L}\p{N}_!']*)", signature)
    return m === nothing ? signature : String(m[1])
end

function add_entry!(entries, signature, text, section)
    push!(get!(Vector{DocEntry}, entries, doc_key(signature)), DocEntry(signature, text, section))
end

function section_text(lines, heading)
    k = findfirst(==(heading), lines)
    k === nothing && return ""
    stop = findnext(l -> startswith(l, "#"), lines, k + 1)
    stop === nothing && (stop = length(lines) + 1)
    return strip(join(lines[k+1:stop-1], "\n"))
end

function bullet_containing(lines, needle)
    k = findfirst(l -> startswith(l, "* ") && occursin(needle, l), lines)
    k === nothing && return ""
    parts = [lines[k][3:end]]
    for line in lines[k+1:end]
        startswith(line, "  ") && !startswith(line, "  *") || break
        push!(parts, strip(line))
    end
    return join(parts, " ")
end

function documentation_files(root::String)
    files = [joinpath(root, "README.md")]
    docs = joinpath(root, "docs")
    isdir(docs) && append!(files, sort!(filter(endswith(".md"), readdir(docs; join = true))))
    return filter(isfile, files)
end

function load_documentation(root::String)
    entries = Dict{String,Vector{DocEntry}}()
    kinds = Dict{String,String}()
    lines = String[]
    for file in documentation_files(root)
        append!(lines, readlines(file))
        push!(lines, "")
    end
    isempty(lines) && return Documentation(entries, kinds)
    for (header, section) in (("| Annotation |", "Contracts"), ("| Declaration |", "Proof declarations"),
                              ("| Tactic |", "Tactics"), ("| Command |", "Command line"))
        for (cell, text) in table_rows(lines, header)
            for signature in code_spans(cell)
                add_entry!(entries, signature, text, section)
            end
        end
    end
    for (cell, text) in table_rows(lines, "| Kind |")
        for name in code_spans(cell)
            kinds[name] = text
        end
    end
    vocabulary = bullet_containing(lines, "using VJL.Spec")
    if !isempty(vocabulary)
        body = replace(vocabulary, r"^With `using VJL.Spec`:\s*" => "")
        body = replace(body, r"\s*\[vocabulary\.jl\].*$" => "")
        for piece in split(body, r";\s*(?:and\s+)?|,\s+and\s+(?=`)")
            m = match(r"^\s*`((bit|lsb_bits|slice)\([^`]*\))`,?\s*(.*?)\.?\s*$", piece)
            m === nothing && continue
            add_entry!(entries, m[1], "With `using VJL.Spec`: " * m[3] * ".", "Contract vocabulary")
        end
    end
    reals = section_text(lines, "## Real numbers")
    if !isempty(reals)
        paragraph = first(split(reals, "\n\n"))
        add_entry!(entries, "VjlReal(x)", replace(paragraph, '\n' => ' '), "Real numbers")
        add_entry!(entries, "closedinterval(lo, hi)", "`all` and `any` also range over `closedinterval(lo, hi)`, the real interval from `lo` to `hi`.", "Real numbers")
        add_entry!(entries, "gamma(x)", "Mathlib's `Real.Gamma`, one of the real operations of contracts.", "Real numbers")
    end
    ensures = get(entries, "@ensures", DocEntry[])
    if !isempty(ensures)
        text = first(ensures).text
        add_entry!(entries, "result", text, "Contracts")
        add_entry!(entries, "old(x)", text, "Contracts")
    end
    quantifiers = bullet_containing(lines, "`all`, `any`, `sum` and `count`")
    if !isempty(quantifiers)
        for name in ("all", "any", "sum", "count")
            add_entry!(entries, "$name(k -> P, xs)", quantifiers, "Contract expressions")
        end
    end
    paragraphs = split(join(lines, "\n"), r"\n\s*\n")
    for p in paragraphs
        prose = replace(p, r"\s*\n\s*" => " ")
        for sentence in split(prose, r"(?<=\.)\s+(?=[A-Z`])")
            for m in eachmatch(r"`(#?vjl_[a-z_0-9]+)[^`]*`", sentence)
                key = String(m[1])
                haskey(entries, key) && continue
                add_entry!(entries, m.match[2:end-1], strip(sentence, ['*', ' ', '|']), "Proofs")
            end
        end
    end
    return Documentation(entries, kinds)
end

function doc_markdown(entries::Vector{DocEntry})
    return join(("**`$(e.signature)`** ($(e.section))\n\n$(e.text)" for e in entries), "\n\n")
end
