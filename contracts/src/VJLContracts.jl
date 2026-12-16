# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

module VJLContracts

export @requires, @ensures, @invariant, @decreases, @modifies, @spec, @library, @model, @instance
export VjlReal, closedinterval

const FORMAT = 1

include("Spec.jl")

abstract type VjlReal <: Real end
function closedinterval end

struct Unsupported <: Exception
    msg::String
end

struct Annotation
    kind::Symbol
    expression::Any
    source::LineNumberNode
    mod::Module
    index::Int
end

struct Declaration
    kind::Symbol
    source::LineNumberNode
    data::NamedTuple
end

mutable struct Registry
    const annotations::Vector{Annotation}
    const declarations::Vector{Declaration}
end

const REGISTRY = :__vjl__

function registry(mod::Module)
    if Base.invokelatest(isdefinedglobal, mod, REGISTRY)
        r = Base.invokelatest(getglobal, mod, REGISTRY)
        r isa Registry || error("$mod defines `$REGISTRY`, the name VJL contracts use for their registry")
        return r
    end
    r = Registry(Annotation[], Declaration[])
    Core.eval(mod, Expr(:const, Expr(:(=), REGISTRY, r)))
    return r
end

Base.@assume_effects :total requires(::Annotation) = nothing
Base.@assume_effects :total ensures(::Annotation) = nothing
Base.@assume_effects :total invariant(::Annotation) = nothing
Base.@assume_effects :total decreases(::Annotation) = nothing
Base.@assume_effects :total modifies(xs...) = nothing

function marker(mod::Module, f::Symbol, ex, source::LineNumberNode)
    ex isa Expr && ex.head === :tuple && f !== :decreases && error("@$f takes one expression")
    r = registry(mod)
    a = Annotation(f, ex, source, mod, length(r.annotations) + 1)
    push!(r.annotations, a)
    return Expr(:call, GlobalRef(VJLContracts, f), QuoteNode(a))
end

macro requires(ex)
    marker(__module__, :requires, ex, __source__)
end

macro ensures(ex)
    marker(__module__, :ensures, ex, __source__)
end

macro invariant(ex)
    marker(__module__, :invariant, ex, __source__)
end

macro decreases(ex...)
    marker(__module__, :decreases, length(ex) == 1 ? ex[1] : Expr(:tuple, ex...), __source__)
end

macro modifies(xs...)
    all(x -> x isa Symbol, xs) || error("@modifies takes parameter names")
    :($(GlobalRef(VJLContracts, :modifies))($(map(esc, xs)...)))
end

declare!(r::Registry, kind::Symbol, source::LineNumberNode, data::NamedTuple) =
    (push!(r.declarations, Declaration(kind, source, data)); nothing)

function declaration(mod::Module, source::LineNumberNode, kind::Symbol, data)
    registry(mod)
    return :($(GlobalRef(VJLContracts, :declare!))($(GlobalRef(mod, REGISTRY)), $(QuoteNode(kind)), $(QuoteNode(source)), $data))
end

malformed(mod, source, message) = declaration(mod, source, :malformed, :((message = $message,)))

macro instance(call)
    call isa Expr && call.head === :call || return malformed(__module__, __source__, "@instance expects f(::T, ...)")
    args = call.args[2:end]
    all(a -> Meta.isexpr(a, :(::), 1), args) ||
        return malformed(__module__, __source__, "@instance expects argument types written as ::T")
    types = Expr(:tuple, (esc(only(a.args)) for a in args)...)
    return declaration(__module__, __source__, :instance, :((f = $(esc(first(call.args))), types = $types)))
end

function spec_domain(body)
    stmts = body isa Expr && body.head === :block ? body.args : Any[body]
    domain = Any[]
    rest = Any[]
    for st in stmts
        if st isa Expr && st.head === :macrocall && st.args[1] === Symbol("@requires")
            any(x -> !(x isa LineNumberNode || Meta.isexpr(x, :macrocall) && x.args[1] === Symbol("@decreases")), rest) &&
                error("@spec: @requires must come before the body")
            given = filter(a -> !(a isa LineNumberNode), st.args[2:end])
            length(given) == 1 || error("@spec: @requires takes one condition")
            push!(domain, given[1])
        else
            push!(rest, st)
        end
    end
    return domain, rest
end

macro spec(def)
    def isa Expr && def.head in (:function, :(=)) || error("@spec takes a function definition")
    sig, body = def.args[1], def.args[2]
    sig isa Expr && sig.head === :(::) && error("@spec: a return type is not supported")
    sig isa Expr && sig.head === :call && sig.args[1] isa Symbol || error("@spec: write `f(x::T, ...)`")
    params = sig.args[2:end]
    all(p -> p isa Expr && p.head === :(::) && length(p.args) == 2 && p.args[1] isa Symbol, params) ||
        error("@spec: every parameter needs a name and a type")
    name = sig.args[1]
    names = [QuoteNode(p.args[1]) for p in params]
    types = [esc(p.args[2]) for p in params]
    ts = gensym(:paramtypes)
    formals = [Expr(:(::), p.args[1], Expr(:ref, ts, i)) for (i, p) in enumerate(params)]
    domain, rest = spec_domain(body)
    condition = isempty(domain) ? nothing : foldr((a, b) -> Expr(:&&, a, b), domain)
    recorded = condition === nothing ? body : Expr(:block, rest...)
    if condition !== nothing
        message = "the arguments of $name lie outside its @requires"
        body = Expr(:block, Expr(:||, condition, :(throw(ArgumentError($message)))), rest...)
    end
    definition = Expr(def.head, Expr(:call, name, formals...), body)
    record = declaration(__module__, __source__, :spec,
                         :((name = $(QuoteNode(name)), f = $(esc(name)), names = Symbol[$(names...)],
                            types = $(esc(ts)), body = $(QuoteNode(recorded)), domain = $(QuoteNode(condition)),
                            method = which($(esc(name)), $(esc(ts))))))
    quote
        let $(esc(ts)) = ($(types...),)
            global $(esc(name))
            Core.@__doc__ $(esc(definition))
            $record
        end
    end
end

macro model(T, S)
    declaration(__module__, __source__, :model, :((T = $(esc(T)), S = $(esc(S)))))
end

macro library(def)
    def isa Expr && def.head === :function || error("@library takes a function with a return type")
    sig, body = def.args[1], def.args[2]
    sig isa Expr && sig.head === :(::) || error("@library: write the return type, `f(x::T)::R`")
    call, result = sig.args[1], sig.args[2]
    call isa Expr && call.head === :call || error("@library: malformed signature")
    params = Any[]
    kwparams = Any[]
    keywords = Symbol[]
    for a in call.args[2:end]
        if a isa Expr && a.head === :parameters
            for k in a.args
                p = k isa Expr && k.head === :kw ? k.args[1] : k
                p isa Symbol && (p = Expr(:(::), p, GlobalRef(Core, :Any)))
                p isa Expr && p.head === :(::) && length(p.args) == 2 && p.args[1] isa Symbol ||
                    return malformed(__module__, __source__, "@library: a keyword needs a name and optionally a type")
                push!(keywords, p.args[1])
                push!(kwparams, p)
            end
        else
            push!(params, a)
        end
    end
    append!(params, kwparams)
    all(a -> a isa Expr && a.head === :(::) && length(a.args) == 2, params) ||
        error("@library: every parameter needs a name and a type")
    names = [string(a.args[1]) for a in params]
    types = Expr(:ref, :Any, (esc(a.args[2]) for a in params)...)
    callee = call.args[1]
    if callee isa Expr && callee.head === :(::)
        names = [string(callee.args[1]); names]
        self, f, documented = esc(callee.args[2]), nothing, esc(callee.args[2])
    else
        self, f, documented = nothing, esc(callee), esc(callee)
    end
    record = declaration(__module__, __source__, :library,
                         :((callee = $f, self = $self, names = $names, types = $types, keywords = $keywords,
                            result = $(esc(result)), body = $(QuoteNode(body)))))
    return :(Core.@__doc__($documented); $record; nothing)
end

include("environment.jl")
include("hook.jl")

end
