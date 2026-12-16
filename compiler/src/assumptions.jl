# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function library_uses!(found::Set{Int}, @nospecialize(x))
    if x isa PrimOp
        x.tag === :ext && push!(found, x.parameters[1])
        foreach(p -> library_uses!(found, p), x.parameters)
    elseif x isa Union{Tuple,AbstractVector}
        foreach(p -> library_uses!(found, p), x)
    elseif x isa Some
        library_uses!(found, something(x))
    elseif parentmodule(typeof(x)) === VJL && isstructtype(typeof(x))
        foreach(i -> isdefined(x, i) && library_uses!(found, getfield(x, i)), 1:fieldcount(typeof(x)))
    end
    return found
end

function reached_library(ctx::Context, roots = [fn.id for fn in ctx.fns if hascontract(fn)])
    found = Set{Int}()
    reached = BitSet()
    foreach(id -> union!(reached, reachable_methods(ctx, id)), roots)
    for id in reached
        foreach(ins -> library_uses!(found, ins.instruction), ctx.fns[id + 1].code)
    end
    return sort!(collect(found))
end

function qualified_name(@nospecialize(f))
    f isa Function && Base.issingletontype(typeof(f)) || return string(f)
    mod = parentmodule(f)
    mod in (Main, Base, Core) && return string(nameof(f))
    return join(vcat(collect(string.(fullname(mod))), string(nameof(f))), ".")
end

function library_signature(spec::LibrarySpec)
    callee = spec.self === nothing ? qualified_name(spec.callee) : "(::$(spec.self))"
    positional = spec.types[1:length(spec.types)-length(spec.keywords)]
    args = join(("::$T" for T in positional), ", ")
    keywords = isempty(spec.keywords) ? "" : "; " * join(spec.keywords, ", ")
    return replace("$callee($args$keywords)", r"\bMain\.Program\." => "")
end

source_text(source::LineNumberNode) = "$(display_path(string(source.file))):$(source.line)"

function assumption_lines(rows)
    isempty(rows) && return String[]
    width = maximum(length(first(r)) for r in rows)
    return ["  " * rpad(a, width) * "   " * b for (a, b) in rows]
end

function library_report(ctx::Context, roots = [fn.id for fn in ctx.fns if hascontract(fn)])
    used = reached_library(ctx, roots)
    isempty(used) && return String[]
    rows = [(library_signature(ctx.library[k + 1]), source_text(ctx.library[k + 1].source)) for k in used]
    head = "assuming $(length(rows)) library contract$(length(rows) == 1 ? "" : "s"):"
    return [head; assumption_lines(rows)]
end
