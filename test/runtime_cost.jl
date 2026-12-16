# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

using Test, InteractiveUtils, VJLContracts

const EXAMPLES = joinpath(@__DIR__, "..", "examples", "basics")
const PROGRAMS = ["Find.jl", "SumTo.jl", "Swap.jl", "DivMod.jl"]
const ANNOTATIONS = Symbol.(["@requires", "@ensures", "@invariant", "@decreases", "@modifies"])

function strip_annotations(ex)
    ex isa Expr || return ex
    keep(a) = !(a isa Expr && a.head === :macrocall && first(a.args) in ANNOTATIONS)
    return Expr(ex.head, (strip_annotations(a) for a in ex.args if keep(a))...)
end

module Annotated
using VJLContracts
end

module Plain
end

for file in PROGRAMS
    source = read(joinpath(EXAMPLES, file), String)
    Base.include_string(Annotated, source, file)
    Core.eval(Plain, strip_annotations(Meta.parseall(source; filename = file)))
end

const CASES = [(:find, (Vector{Int64}, Int64)), (:sumto, (Int64,)), (:swap!, (Vector{Int64}, Int64, Int64)),
               (:divmod, (Int64, Int64))]

contract_reference(@nospecialize(a)) = a isa GlobalRef && a.mod === VJLContracts ||
    a isa Core.MethodInstance && a.def.module === VJLContracts ||
    a isa Core.CodeInstance && a.def.def.module === VJLContracts ||
    a isa QuoteNode && a.value isa VJLContracts.Annotation

calls_contracts(ci) = any(st -> contract_reference(st) ||
                                Meta.isexpr(st, (:call, :invoke)) && any(contract_reference, st.args), ci.code)

normalized(text) = replace(text, r"julia_[A-Za-z_!]+_\d+" => "julia_f", r"j_[A-Za-z_!]+_\d+" => "j_f",
                           r"^\s*;.*$"m => "", r"#\s.*$"m => "", r"\"[^\"]*\"" => "\"\"",
                           r"\.set\s+\"\",\s*\d+" => ".set", r"[ \t]+" => " ", r" +$"m => "")

@testset "contracts cost nothing at run time" begin
    for (name, types) in CASES
        f, g = getglobal(Annotated, name), getglobal(Plain, name)
        unoptimized = only(code_typed(f, types; optimize = false)).first
        @test calls_contracts(unoptimized)
        optimized = only(code_typed(f, types; optimize = true)).first
        @test !calls_contracts(optimized)
        @test normalized(sprint(io -> code_native(io, f, types; debuginfo = :none))) ==
              normalized(sprint(io -> code_native(io, g, types; debuginfo = :none)))
    end
end
