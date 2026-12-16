# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

const CONTRACTS_FORMAT = 1

struct PackageArguments
    command::String
    dir::String
    files::Vector{String}
    cache::Bool
    target::Union{Nothing,String}
    all::Bool
    write::Bool
    workload::Union{Nothing,String}
end

function package_arguments(args)
    command = args[1]
    dir, files, cache, target, everything, write, workload = nothing, String[], true, nothing, false, false, nothing
    k = 2
    while k <= length(args)
        a = args[k]
        if a in ("--package", "--file", "--module", "--run") && k < length(args)
            v = args[k+1]
            a == "--package" ? (dir = v) : a == "--file" ? push!(files, v) : a == "--run" ? (workload = v) : (target = v)
            k += 2
            continue
        elseif a == "--no-cache"
            cache = false
        elseif a == "--all"
            everything = true
        elseif a == "--write"
            write = true
        elseif startswith(a, "--")
            return nothing
        elseif command == "init" && dir === nothing
            dir = a
        else
            push!(files, a)
        end
        k += 1
    end
    dir === nothing && return nothing
    return PackageArguments(command, dir, files, cache, target, everything, write, workload)
end

function package_file(dir, file)
    for path in (abspath(file), abspath(joinpath(dir, file)))
        ispath(path) && return realpath(path)
    end
    return abspath(joinpath(dir, file))
end

function select_unit(units, dir, file)
    path = package_file(dir, file)
    k = findfirst(u -> u.file == path || u.proof == path, units)
    k === nothing && throw(Failure("rejected", "$file is neither a source file with contracts nor its proof file; " *
                                                "the files with contracts are " * join((relpath(u.file, dir) for u in units), ", ")))
    return units[k]
end

function check_contracts_format()
    VJLContracts.FORMAT == CONTRACTS_FORMAT ||
        throw(Failure("infrastructure-error", "the loaded VJLContracts ($(pathof(VJLContracts))) has format $(VJLContracts.FORMAT); this VJL reads format $CONTRACTS_FORMAT"))
end

function package_session(dir)
    check_contracts_format()
    pkg = phase(() -> load_package(dir), "loading the package")
    session = Session(pkg)
    return session, package_units(session, pkg)
end

function package_main(args::Vector{String})
    parsed = isempty(args) ? nothing : package_arguments(args)
    commands = ("verify", "emit", "proof", "gen", "check", "prepare", "instances", "init")
    if parsed === nothing || !(parsed.command in commands) ||
       (parsed.command in ("check", "prepare") && length(parsed.files) != 1) ||
       (parsed.command in ("emit", "gen") && length(parsed.files) > 1)
        print(stderr, USAGE)
        return 2
    end
    io = parsed.command in ("check", "prepare", "verify") ? stdout : stderr
    try
        return run_package_command(parsed)
    catch e
        if e isa Unsupported
            println(io, "rejected: compile-error: ", indented(e.msg))
            return 1
        elseif e isa Failure
            println(io, e.kind, ": ", indented(e.msg))
            return e.kind == "rejected" ? 1 : 2
        end
        e isa InterruptException && rethrow()
        println(io, "infrastructure-error: ", indented("unexpected error, no verdict:\n" * sprint(showerror, e, catch_backtrace())))
        return 2
    end
end

function run_package_command(a::PackageArguments)
    a.command == "init" && return init_package(a.dir)
    a.command == "verify" && return (check_contracts_format(); verify_package(a.dir; cache = a.cache, files = a.files))
    a.command == "instances" && return print_instances(a.dir; workload = a.workload)
    session, units = package_session(a.dir)
    selected = isempty(a.files) ? units : [select_unit(units, session.root.dir, f) for f in a.files]
    if a.command == "emit"
        for unit in selected
            length(selected) > 1 && println("-- ", unit.name, " from ", package_path(unit.package, unit.file))
            print(first(compile_unit(session, unit)))
        end
    elseif a.command == "gen"
        for unit in selected
            println(write_generated(unit.name, first(compile_unit(session, unit))))
        end
    elseif a.command == "proof"
        for unit in selected
            program, ctx = compile_unit(session, unit)
            text = Base.invokelatest(automatic_proof, unit.name, ctx)
            if !a.write
                length(selected) > 1 && println("-- ", package_path(unit.package, unit.proof))
                print(text)
            elseif isfile(unit.proof)
                println(stderr, "kept ", package_path(unit.package, unit.proof))
            else
                mkpath(dirname(unit.proof))
                write(unit.proof, text)
                println(stderr, "wrote ", package_path(unit.package, unit.proof))
            end
        end
    elseif a.command == "check"
        unit = only(selected)
        program, ctx = phase(() -> compile_unit(session, unit), "Julia lowering and contract translation")
        proof = isfile(unit.proof) ? unit.proof : nothing
        cache = check_cache_dir(unit.name, unit.file, proof)
        return check_program(unit.name, program, ctx, proof, cache; target = a.target, all = a.all,
                             local_roots = proof === nothing ? nothing : package_proof_roots(session, unit.package))
    elseif a.command == "prepare"
        file = package_file(session.root.dir, only(a.files))
        unit = editor_unit(units, session.root, file)
        program, ctx = phase(() -> compile_unit(session, unit), "Julia lowering and contract translation")
        write_generated(unit.name, program)
        cache = check_cache_dir(unit.name, unit.file, isfile(unit.proof) ? unit.proof : nothing)
        return check_program(unit.name, program, ctx, file, cache; local_roots = package_proof_roots(session, unit.package),
                             publish = editor_library())
    end
    return 0
end

function editor_unit(units, pkg::PackageInfo, file)
    proofs = joinpath(pkg.dir, "vjl")
    endswith(file, ".lean") && isfile(file) && startswith(file, proofs * "/") ||
        throw(Failure("rejected", "$file is not a Lean file in $proofs"))
    isempty(units) && throw(Failure("rejected", "$(pkg.name) has no source file with contracts"))
    k = findfirst(u -> u.proof == file, units)
    k === nothing || return units[k]
    lines = strip.(readlines(file))
    k = findfirst(u -> "import Gen.$(u.name)" in lines, units)
    return units[something(k, 1)]
end

function print_instances(dir; workload = nothing)
    session, _ = package_session(dir)
    pkg = session.root
    if workload !== nothing
        isfile(workload) || throw(Failure("rejected", "cannot read $workload"))
        try
            Base.invokelatest(Base.include, Module(:VJLWorkload), abspath(workload))
        catch e
            e isa InterruptException && rethrow()
            println(stderr, "vjl: $workload stopped with an error; listing the calls made before it:\n  ",
                    indented(sprint(showerror, e)))
        end
    end
    declared = package_instances(session, pkg)
    found = Dict{String,Vector{String}}()
    for m in package_methods(session, pkg.mod)
        has_contract(m) || continue
        m.sig isa DataType && all(concrete_argument, m.sig.parameters[2:end]) && continue
        for mi in Base.specializations(m)
            T = mi.specTypes
            T isa DataType && all(concrete_argument, T.parameters[2:end]) || continue
            haskey(declared, T) && continue
            F = T.parameters[1]
            F <: Function && Base.issingletontype(F) || continue
            context = :module => m.module
            args = join(("::" * sprint(show, P; context) for P in T.parameters[2:end]), ", ")
            push!(get!(Vector{String}, found, package_path(pkg, source_file(m))), "@instance $(nameof(F.instance))($args)")
        end
    end
    for file in sort!(collect(keys(found)))
        println("# ", file)
        foreach(println, sort!(unique!(found[file])))
    end
    isempty(found) && println(stderr, "vjl: no undeclared concrete calls of generic methods with contracts were found")
    return 0
end

function edit_section!(lines, header, key, line)
    k = findfirst(l -> strip(l) == header, lines)
    if k !== nothing
        stop = something(findnext(l -> startswith(strip(l), "["), lines, k + 1), length(lines) + 1)
        any(l -> occursin(Regex("^\\s*\\Q$key\\E\\s*="), l), lines[k+1:stop-1]) && return false
    end
    if k === nothing
        isempty(lines) || isempty(strip(lines[end])) || push!(lines, "")
        push!(lines, header, line)
    else
        insert!(lines, k + 1, line)
    end
    return true
end

const TEST_UUID = "8dfed614-e22c-5e08-85e1-65c5234f0b40"

function add_dependencies!(path, entries, sources)
    lines = isfile(path) ? readlines(path) : String[]
    changed = false
    for (key, line) in entries
        changed |= edit_section!(lines, "[deps]", key, line)
    end
    for (key, line) in sources
        changed |= edit_section!(lines, "[sources]", key, line)
    end
    changed && write(path, join(lines, "\n") * "\n")
    return changed
end

const WORKFLOW = """
name: VJL
on: [push, pull_request]
jobs:
  verify:
    runs-on: ubuntu-24.04
    steps:
      - uses: actions/checkout@v4
      - uses: actions/checkout@v4
        with:
          repository: \${{ vars.VJL_REPOSITORY }}
          path: .vjl
      - run: sudo apparmor_parser -r -T /usr/share/apparmor/extra-profiles/bwrap-userns-restrict
      - run: .vjl/scripts/install.sh --install-elan --install-julia "\$HOME/julia" --bin-dir "\$HOME/.local/bin"
      - run: julia --project=. -e 'using Pkg; Pkg.instantiate()'
      - run: vjl verify --package .
"""

function init_package(dir)
    isdir(dir) || throw(Failure("infrastructure-error", "$dir is not a directory"))
    dir = realpath(dir)
    name, _ = project_info(dir)
    done = String[]
    contracts = relpath(joinpath(ROOT, "contracts"), dir)
    uuid = string(Base.PkgId(VJLContracts).uuid)
    if add_dependencies!(joinpath(dir, "Project.toml"), ["VJLContracts" => "VJLContracts = \"$uuid\""],
                         ["VJLContracts" => "VJLContracts = {path = \"$contracts\"}"])
        push!(done, "added VJLContracts to Project.toml, from $contracts")
    end
    vjl = joinpath(dir, "vjl")
    if !isdir(vjl)
        mkpath(vjl)
        write(VJLContracts.receipt_path(dir), RECEIPT_HEADER * "\n")
        push!(done, "created vjl/ for proofs and the receipt")
    end
    testdir = mkpath(joinpath(dir, "test"))
    testproject = joinpath(testdir, "Project.toml")
    if isfile(testproject)
        add_dependencies!(testproject, ["VJLContracts" => "VJLContracts = \"$uuid\"", "Test" => "Test = \"$TEST_UUID\""],
                          ["VJLContracts" => "VJLContracts = {path = \"$(relpath(joinpath(ROOT, "contracts"), testdir))\"}"]) &&
            push!(done, "added VJLContracts and Test to test/Project.toml")
    else
        lines = readlines(joinpath(dir, "Project.toml"))
        changed = edit_section!(lines, "[extras]", "Test", "Test = \"$TEST_UUID\"")
        if !any(l -> strip(l) == "[targets]", lines)
            push!(lines, "", "[targets]", "test = [\"Test\"]")
            changed = true
        end
        changed && (write(joinpath(dir, "Project.toml"), join(lines, "\n") * "\n"); push!(done, "added Test as a test dependency"))
    end
    runtests = joinpath(testdir, "runtests.jl")
    hook = """
    using Test, VJLContracts, $name

    @testset "$name contracts" begin
        @test VJLContracts.verify_package($name)
        @test isempty(VJLContracts.check_environment($name))
    end
    """
    if !isfile(runtests)
        write(runtests, hook)
        push!(done, "wrote test/runtests.jl, which verifies the package")
    elseif !occursin("verify_package", read(runtests, String))
        open(io -> print(io, "\n", hook), runtests, "a")
        push!(done, "added the verification to test/runtests.jl")
    end
    workflow = joinpath(dir, ".github", "workflows", "vjl.yml")
    if !isfile(workflow)
        mkpath(dirname(workflow))
        write(workflow, WORKFLOW)
        push!(done, "wrote .github/workflows/vjl.yml; set the repository variable VJL_REPOSITORY to VJL's repository")
    end
    foreach(d -> println(d), isempty(done) ? ["$name is already set up for VJL"] : done)
    return 0
end
