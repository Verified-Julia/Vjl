# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

bridged_type(@nospecialize(T)) =
    T === Bool || T === Nothing || T === BigInt || T === Float64 || isfixed(T) ||
    (T isa DataType && T <: Vector && bridged_type(eltype(T))) ||
    (T isa DataType && T <: Tuple && isconcretetype(T) && all(bridged_type, T.parameters))

bridge_name(caller::Unit) = "VjlBridge." * caller.name

function bridge_claims(caller::UnitResult, callee::UnitResult, specs)
    claims, steps = String[], String[]
    for spec in specs
        sig = spec.origin.signature
        all(bridged_type, [collect(sig.parameters[2:end]); spec.result]) ||
            unsupported("$(package_signature(sig)) takes or returns a value whose encoding numbers symbols or struct types, and each file numbers them on its own")
        isempty(callee.ctx.globals) ||
            unsupported("$(callee.unit.name) reads globals, whose cells a caller's heap does not hold")
        k = findfirst(s -> s === spec, caller.ctx.library)
        i = findfirst(f -> f.sig == sig && !f.inbounds && hascontract(f), callee.ctx.fns)
        (k === nothing || i === nothing) && unsupported("$(callee.unit.name) does not specify $(package_signature(sig))")
        fn = "_root_.$(callee.unit.name).$(callee.ctx.fns[i].name)"
        lib = "_root_.$(caller.unit.name).$(library_proof_name(caller.ctx, k - 1)).spec"
        push!(claims, "Implements $fn.spec $fn.self $lib")
        push!(steps, "vjl_implements $fn.spec $lib")
    end
    return claims, steps
end

function bridge_program(caller::UnitResult, callee::UnitResult, claims)
    name = bridge_name(caller.unit)
    return """
        import Vjl
        import Gen.$(caller.unit.name)
        import Gen.$(callee.unit.name)
        set_option autoImplicit false
        open Vjl

        namespace $name

        def Claims : Prop :=
          $(join(claims, " ∧\n  "))

        end $name
        """
end

function bridge_proof(caller::UnitResult, steps)
    name = bridge_name(caller.unit)
    body = length(steps) == 1 ? "  " * only(steps) :
           "  refine ⟨" * join(fill("?_", length(steps)), ", ") * "⟩\n" * join(("  · " * s for s in steps), "\n")
    return """
        import Gen.$name
        import Vjl.Proof.Implements
        namespace $name
        theorem verified : Claims := by
          unfold Claims
        $body
        end $name
        """
end

function bridge_key(name, programs, text)
    io = IOBuffer()
    println(io, "vjl-bridge-1\n", source_digest(), '\n', VERSION, '\n', name)
    foreach(p -> println(io, "program ", bytes2hex(sha256(p))), programs)
    println(io, "proof ", bytes2hex(sha256(text)))
    return bytes2hex(sha256(take!(io)))
end

function bridge!(session::Session, results::Dict{String,UnitResult}, bridges::Dict{Tuple{String,String},Standing},
                 caller::UnitResult, callee::Unit; cache = true)
    get!(bridges, (caller.unit.name, callee.name)) do
        target = get(results, callee.name, nothing)
        (target === nothing || target.status !== :verified) &&
            return Standing(false, "the proof of $(package_path(callee.package, callee.file)) does not check")
        specs = sort!([s for s in caller.used if s.origin isa DependencyOrigin && s.origin.unit.name == callee.name];
                      by = s -> package_signature(s.origin.signature))
        why = "the contracts $(caller.unit.name) assumes are not proved to follow from those $(callee.name) proves"
        try
            claims, steps = bridge_claims(caller, target, specs)
            name = bridge_name(caller.unit)
            program, text = bridge_program(caller, target, claims), bridge_proof(caller, steps)
            key = bridge_key(name, [target.program, caller.program, program], text)
            cache && cached_verdict(key) && return Standing(true, "")
            println(stderr, "vjl: checking that the contracts $(caller.unit.name) assumes follow from those $(callee.name) proves")
            imports = union(caller.ctx.spec_imports, target.ctx.spec_imports)
            verify_program(name, program, nothing, nothing; imports, text,
                           dependencies = [(target.unit.name, target.program), (caller.unit.name, caller.program)])
            record_verdict(key)
            return Standing(true, "")
        catch e
            e isa Unsupported && return Standing(false, "$why: " * e.msg)
            e isa Failure && return Standing(false, "$why: " * e.msg)
            rethrow()
        end
    end
end
