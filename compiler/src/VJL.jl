# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

module VJL

export @requires, @ensures, @invariant, @decreases, @modifies, @spec, @library, @model, @instance
export VjlReal, closedinterval

include("contracts.jl")
include("ir.jl")
include("primitive_info.jl")
include("primitives.jl")
include("primitive_evidence.jl")
include("context.jl")
include("exceptions.jl")
include("analysis.jl")
include("array_layout.jl")
include("dict.jl")
include("matrix.jl")
include("matrix_storage.jl")
include("array_storage.jl")
include("array_growth.jl")
include("calls.jl")
include("lower.jl")
include("layout.jl")
include("module.jl")
include("contract_expr.jl")
include("contract_bounds.jl")
include("spec.jl")
include("math.jl")
include("witness.jl")
include("emit.jl")
include("lean_library.jl")
include("cli.jl")
include("check.jl")
include("assumptions.jl")
include("package.jl")
include("package_cli.jl")
include("package_bridge.jl")
include("receipt.jl")
include("package_commands.jl")

module Sample
using ..VJL
include("sample.jl")
end

if ccall(:jl_generating_output, Cint, ()) == 1
    let ctx = compile_module(Sample)
        emit(ctx, "Sample")
        automatic_proof("Sample", ctx)
    end
    precompile(main, (Vector{String},))
    precompile(verify, (String, Nothing))
    precompile(verify, (String, String))
    precompile(verify_program, (String, String, Context, Nothing))
    precompile(check_primitive_sources, (Context,))
end

end
