# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

using VJL

const ROOT = normpath(joinpath(@__DIR__, ".."))
include("examples.jl")
const SIGNATURES = joinpath(@__DIR__, "primitive-signatures.tsv")

function conformance_context(mod)
    function collect_calls(ctx)
        for (f, args) in Base.invokelatest(getglobal, mod, :CASES)
            signature = Tuple{typeof(f), map(typeof, args)...}
            Base.invokelatest(VJL.function_id!, ctx, signature)
        end
        return ctx
    end
    try
        return collect_calls(VJL.Context(mod))
    catch e
        e isa VJL.NeedExceptions || rethrow()
    end
    VJL.exception_cell!(mod)
    return collect_calls(Base.invokelatest(VJL.Context, mod; exceptions = true))
end

function proof_rules()
    probe = joinpath(@__DIR__, "conformance", "SymbolicRules.lean")
    lines = readlines(Cmd(`lake -q lean $probe`; dir = ROOT))
    rules = Set(Symbol(chopprefix(s, "rule\t")) for s in lines if startswith(s, "rule\t"))
    isempty(rules) && error("Lean reported no symbolic primitive rules")
    return rules
end

function support(evidence, rules, conformance)
    evidence.columns[1] == "library" && return conformance ? "library assumption exercised with a test implementation" : "library assumption"
    tags = VJL.operation_tags(evidence.operation)
    proof = isempty(tags) ? "compiler lowers to model instructions" : all(in(rules), tags) ? "symbolic rule" : "runtime model"
    return "$proof; " * (conformance ? "in Julia differential corpus" : "selected by compiler")
end

function package_rows(dir)
    session, units = VJL.package_session(dir)
    for unit in units
        _, ctx = VJL.compile_unit(session, unit)
        for evidence in VJL.selected_primitives(ctx)
            tags = join(string.(VJL.operation_tags(evidence.operation)), ",")
            println(join(["row"; relpath(unit.file, ROOT); evidence.columns; tags], '\t'))
            evidence.columns[1] == "library" || println("method\t", VJL.method_key(evidence))
        end
    end
    return 0
end

function package_support(columns, tags, rules)
    columns[1] == "library" && return "library assumption"
    proof = isempty(tags) ? "compiler lowers to model instructions" : all(in(rules), tags) ? "symbolic rule" : "runtime model"
    return "$proof; selected by compiler"
end

function example_packages!(methods, rows, rules)
    environment = merge(filter(p -> !(first(p) in ("JULIA_PROJECT", "JULIA_LOAD_PATH")), ENV),
                        Dict("JULIA_LOAD_PATH" => "@:$(joinpath(ROOT, "compiler")):@stdlib"))
    julia = Base.julia_cmd()
    packages = joinpath(ROOT, "examples", "packages")
    for name in sort(readdir(packages))
        dir = joinpath(packages, name)
        isfile(joinpath(dir, "Project.toml")) || continue
        run(setenv(`$julia --startup-file=no --project=$dir -e "using Pkg; Pkg.instantiate()"`, environment))
        out = read(setenv(`$julia --startup-file=no --project=$dir $(@__FILE__) --package-rows $dir`, environment), String)
        for line in split(out, '\n'; keepempty = false)
            kind, rest = split(line, '\t'; limit = 2)
            if kind == "method"
                push!(methods, rest)
            elseif kind == "row"
                fields = split(rest, '\t')
                program, columns, tags = fields[1], fields[2:end-1], Symbol.(split(fields[end], ','; keepempty = false))
                push!(rows, join([program; columns; package_support(columns, tags, rules)], '\t'))
            end
        end
    end
end

function registry_rows()
    rules = proof_rules()
    methods = Set{String}()
    rows = Set{String}()
    example_packages!(methods, rows, rules)
    folders = [("test/conformance", true); [(relpath(d, ROOT), false) for d in example_groups()]; ("test/tactics", false)]
    for (folder, conformance) in folders
        dir = joinpath(ROOT, folder)
        for name in sort(readdir(dir))
            endswith(name, ".jl") || continue
            path = joinpath(dir, name)
            mod = VJL.load_program(path)
            ctx = if conformance
                conformance_context(mod)
            else
                try
                    Base.invokelatest(VJL.compile_module, mod)
                catch e
                    e isa VJL.Unsupported && occursin("no function has", e.msg) && continue
                    rethrow()
                end
            end
            for evidence in VJL.selected_primitives(ctx)
                row = evidence.columns
                row[1] == "library" || push!(methods, VJL.method_key(evidence))
                push!(rows, join([folder * "/" * name; row; support(evidence, rules, conformance)], '\t'))
            end
        end
    end
    return methods, rows
end

function check_file(path, header, rows, record)
    text = join([header; sort!(collect(rows))], '\n') * "\n"
    record && write(path, text)
    if isfile(path) && read(path, String) == text
        println(basename(path), ": ", length(rows), " source-bound selections agree")
        return true
    end
    previous = isfile(path) ? Set(eachline(path)) : Set{String}()
    for row in Iterators.take(sort!(collect(setdiff(rows, previous))), 8)
        println("  new selection  ", row)
    end
    for row in Iterators.take(sort!(collect(setdiff(previous, [split(header, '\n'); collect(rows)]))), 8)
        println("  stale selection  ", row)
    end
    return false
end

function main()
    length(ARGS) == 2 && ARGS[1] == "--package-rows" && return package_rows(ARGS[2])
    ARGS in (String[], ["--record"]) || error("usage: julia --project=compiler test/primitive_evidence.jl [--record]")
    VERSION == VJL.TESTED_JULIA && Base.GIT_VERSION_INFO.commit == VJL.PRIMITIVE_SOURCE_COMMIT || error("unexpected Julia revision")
    methods, rows = registry_rows()
    record = ARGS == ["--record"]
    stamp = "# Julia $VERSION $(VJL.PRIMITIVE_SOURCE_COMMIT)"
    checks = [check_file(VJL.PRIMITIVE_METHODS_FILE, "$stamp\ncallee\tprovider\tmethod\tsource\tline\tsha256_or_commit\toperation", methods, record),
              check_file(SIGNATURES, "$stamp\nprogram\trole\tcallee\tprovider\tmethod\tsource\tline\tsha256_or_commit\tsignature\tresult\toperands\toperation\tevidence", rows, record)]
    return all(checks) ? 0 : 1
end

exit(main())
