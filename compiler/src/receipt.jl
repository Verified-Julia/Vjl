# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

const RECEIPT_HEADER = "# VJL receipt. A record and a cache key, not evidence: `vjl verify --package` checks every proof again, and VJLContracts.check_environment compares these methods with the running process."

function vjl_version()
    m = match(r"(?m)^version\s*=\s*\"([^\"]*)\"", read(joinpath(ROOT, "compiler", "Project.toml"), String))
    return m === nothing ? "unknown" : String(m[1])
end

function method_row(kind, unit, role, @nospecialize(sig), m::Method, extra = String[])
    fields = [kind, unit, role, VJLContracts.signature_text(sig), VJLContracts.method_module(m),
              VJLContracts.method_file(m), string(m.line), VJLContracts.file_digest(m)]
    return join(vcat(fields, extra), '\t')
end

function relied_rows(result::UnitResult)
    ctx = result.ctx
    name = result.unit.name
    rows = String[]
    for fn in ctx.fns
        m = which(fn.sig)
        if hascontract(fn)
            typed = sprint(show, Base.code_typed_by_type(fn.sig; optimize = false))
            contract = sprint(show, (fn.requires, fn.ensures, fn.modifies))
            push!(rows, method_row("verified", name, "contract", fn.sig, m,
                                   [bytes2hex(sha256(typed)), bytes2hex(sha256(contract))]))
        else
            push!(rows, method_row("relies", name, "compiled", fn.sig, m))
        end
    end
    for spec in result.used
        if spec.origin isa DependencyOrigin
            push!(rows, method_row("relies", name, "contract", spec.origin.signature, spec.origin.method))
        elseif isempty(spec.keywords)
            target = spec.self === nothing ? Core.Typeof(spec.callee) : spec.self
            sig = Tuple{target, spec.types...}
            m = try
                which(sig)
            catch
                nothing
            end
            m === nothing || push!(rows, method_row("relies", name, "library", sig, m))
        end
    end
    for selection in values(ctx.selections)
        selection.role === :library && continue
        selection.signature.parameters[1] <: Core.Builtin && continue
        push!(rows, method_row("relies", name, "primitive", selection.signature, selection.method))
    end
    return rows
end

function write_receipt(session::Session, results)
    pkg = session.root
    dir = joinpath(pkg.dir, "vjl")
    rows = String[]
    for r in results
        r.status === :verified && r.ctx !== nothing || continue
        proof = isfile(r.unit.proof) ? package_path(pkg, r.unit.proof) : "automatic"
        digest = isfile(r.unit.proof) ? bytes2hex(sha256(read(r.unit.proof))) : ""
        push!(rows, join(["unit", r.unit.name, package_path(pkg, r.unit.file), proof,
                          bytes2hex(sha256(r.program)), digest], '\t'))
        append!(rows, relied_rows(r))
    end
    versions = join(["versions", vjl_version(), string(VERSION), LEAN_REVISION], '\t')
    text = join([RECEIPT_HEADER; versions; sort!(unique!(rows))], '\n') * "\n"
    path = VJLContracts.receipt_path(pkg.dir)
    try
        mkpath(dir)
        isfile(path) && read(path, String) == text && return
        write(path, text)
    catch e
        e isa Base.IOError || e isa SystemError || rethrow()
        println(stderr, "vjl: cannot write $path: ", sprint(showerror, e))
    end
end
