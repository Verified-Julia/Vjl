# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

const JS = Base.JuliaSyntax

const CLAUSE_MACROS = ("requires", "ensures", "modifies", "invariant", "decreases", "impure")
const DEFINITION_MACROS = ("spec", "library")

struct Clause
    kind::String
    first::Int
    last::Int
    expression::String
end

struct Definition
    name::String
    kind::String
    first::Int
    last::Int
    name_first::Int
    name_last::Int
    signature::String
    params::Vector{String}
    clauses::Vector{Clause}
end

struct Directive
    line::Int
    expression::String
end

struct SyntaxError
    first::Int
    last::Int
    message::String
end

struct JuliaFile
    definitions::Vector{Definition}
    directives::Vector{Directive}
    errors::Vector{SyntaxError}
    macros::Vector{Tuple{String,Int,Int}}
end

kind_name(n) = string(JS.kind(n))
node_children(n) = JS.is_leaf(n) ? [] : collect(JS.children(n))
node_range(n) = JS.byte_range(n)
node_text(n) = String(JS.sourcetext(n))

function macro_name(n)
    kind_name(n) == "macrocall" || return nothing
    cs = node_children(n)
    isempty(cs) && return nothing
    name = node_text(cs[1])
    return String(lstrip(split(name, '.')[end], '@'))
end

function call_of(sig)
    k = kind_name(sig)
    cs = node_children(sig)
    k in ("where", "::") && !isempty(cs) && return call_of(cs[1])
    k == "call" && return sig
    return nothing
end

function definition_parts(n)
    k = kind_name(n)
    k in ("function", "=") || return nothing
    cs = node_children(n)
    isempty(cs) && return nothing
    call = call_of(cs[1])
    call === nothing && return nothing
    parts = node_children(call)
    isempty(parts) && return nothing
    target = parts[1]
    kind_name(target) in ("Identifier", ".", "::", "curly") || return nothing
    nk = kind_name(target)
    name_node = nk == "curly" ? node_children(target)[1] : nk == "::" ? last(node_children(target)) : target
    if kind_name(name_node) == "."
        inner = node_children(name_node)
        name_node = isempty(inner) ? name_node : last(inner)
    end
    name = replace(node_text(name_node), r"^:\(?|\)$" => "")
    params = String[]
    for p in parts[2:end]
        pk = kind_name(p)
        if pk == "parameters"
            continue
        elseif pk == "Identifier"
            push!(params, node_text(p))
        elseif pk in ("::", "=", "kw") && !isempty(node_children(p))
            first = node_children(p)[1]
            kind_name(first) == "Identifier" && push!(params, node_text(first))
            kind_name(first) == "::" && !isempty(node_children(first)) && push!(params, node_text(node_children(first)[1]))
        end
    end
    body = length(cs) >= 2 ? cs[end] : nothing
    return (; name, name_range = node_range(name_node), signature = node_text(cs[1]), params, body)
end

function collect_clauses!(clauses, n)
    k = kind_name(n)
    k in ("function", "->") && return clauses
    if k == "macrocall"
        m = macro_name(n)
        if m in CLAUSE_MACROS
            cs = node_children(n)
            expression = String(strip(join((strip(node_text(c)) for c in cs[2:end]), " ")))
            r = node_range(n)
            push!(clauses, Clause(m, first(r), last(r), expression))
            return clauses
        end
    end
    foreach(c -> collect_clauses!(clauses, c), node_children(n))
    return clauses
end

function collect_definitions!(defs, macros, n, wrapper = nothing)
    k = kind_name(n)
    if k == "macrocall"
        m = macro_name(n)
        r = node_range(n)
        m === nothing || push!(macros, (m, first(r), first(r) + ncodeunits(m)))
        if m in DEFINITION_MACROS
            for c in node_children(n)[2:end]
                collect_definitions!(defs, macros, c, (m, n))
            end
            return defs
        end
    end
    d = definition_parts(n)
    if d !== nothing
        outer = wrapper === nothing ? n : wrapper[2]
        r = node_range(outer)
        clauses = Clause[]
        d.body === nothing || collect_clauses!(clauses, d.body)
        push!(defs, Definition(d.name, wrapper === nothing ? "function" : wrapper[1], first(r), last(r),
                               first(d.name_range), last(d.name_range), d.signature, d.params, clauses))
        d.body === nothing || collect_macros!(macros, d.body)
        return defs
    end
    for c in node_children(n)
        collect_definitions!(defs, macros, c)
    end
    return defs
end

function collect_macros!(macros, n)
    if kind_name(n) == "macrocall"
        m = macro_name(n)
        r = node_range(n)
        m === nothing || push!(macros, (m, first(r), first(r) + ncodeunits(m)))
    end
    foreach(c -> collect_macros!(macros, c), node_children(n))
end

const DIRECTIVE = r"^\s*#>\s*(\S.*?)\s*$"

function parse_julia(text::String)
    errors = SyntaxError[]
    try
        JS.parseall(JS.SyntaxNode, text; filename = "source.jl")
    catch e
        if e isa JS.ParseError
            for d in e.diagnostics
                push!(errors, SyntaxError(JS.first_byte(d), JS.last_byte(d), d.message))
            end
        else
            push!(errors, SyntaxError(1, 1, sprint(showerror, e)))
        end
    end
    defs = Definition[]
    macros = Tuple{String,Int,Int}[]
    try
        tree = JS.parseall(JS.SyntaxNode, text; filename = "source.jl", ignore_errors = true)
        collect_definitions!(defs, macros, tree)
    catch
    end
    directives = Directive[]
    for (k, line) in enumerate(split(text, '\n'))
        m = match(DIRECTIVE, line)
        m === nothing || push!(directives, Directive(k - 1, m[1]))
    end
    unique!(macros)
    return JuliaFile(defs, directives, errors, macros)
end

function definition_at(file::JuliaFile, offset::Int)
    best = nothing
    for d in file.definitions
        d.first <= offset <= d.last || continue
        (best === nothing || d.last - d.first < best.last - best.first) && (best = d)
    end
    return best
end

definitions_named(file::JuliaFile, name) = filter(d -> d.name == name, file.definitions)
