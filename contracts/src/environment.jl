# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

module SignatureContext
end

signature_text(@nospecialize(sig)) = sprint(show, sig; context = :module => SignatureContext)

function method_file(m::Method)
    file = string(m.file)
    root = Base.moduleroot(m.module)
    dir = root === Base || root === Core || root === Main ? nothing : pkgdir(root)
    if dir !== nothing && isfile(file)
        r = relpath(realpath(file), realpath(dir))
        startswith(r, "..") || return string(nameof(root), "/", join(splitpath(r), "/"))
    end
    return file
end

method_module(m::Method) = join(string.(fullname(m.module)), ".")

file_digest(path::AbstractString) = isfile(path) ? string(Base._crc32c(read(path)); base = 16, pad = 8) : ""

file_digest(m::Method) = file_digest(string(m.file))

receipt_path(dir::AbstractString) = joinpath(dir, "vjl", "receipt.tsv")

function resolution_scope()
    scope = Module(:VJLEnvironment)
    for m in values(Base.loaded_modules)
        name = nameof(m)
        Base.invokelatest(isdefinedglobal, scope, name) && continue
        Core.eval(scope, Expr(:const, Expr(:(=), name, m)))
    end
    return scope
end

function check_environment(pkg::Module; receipt = nothing)
    dir = pkgdir(pkg)
    path = something(receipt, dir === nothing ? "" : receipt_path(dir))
    isfile(path) || return ["$(nameof(pkg)) has no receipt at $path; run `vjl verify --package` first"]
    scope = resolution_scope()
    problems = String[]
    for line in eachline(path)
        fields = split(line, '\t')
        length(fields) >= 8 && fields[1] in ("verified", "relies") || continue
        _, unit, role, text, mod, file, number, digest = fields
        sig = try
            Base.invokelatest(Core.eval, scope, Meta.parse(text))
        catch
            push!(problems, "$unit relies on $text ($role), which does not resolve in this process")
            continue
        end
        m = try
            Base.invokelatest(which, sig)
        catch
            push!(problems, "$unit relies on $text ($role), which now has no unique method")
            continue
        end
        found = (method_module(m), method_file(m), string(m.line))
        if found != (mod, file, number)
            push!(problems, "$unit relies on $text ($role) as the method at $file:$number in $mod; " *
                            "this process calls the method at $(found[2]):$(found[3]) in $(found[1])")
        elseif !isempty(digest) && file_digest(m) != digest
            push!(problems, "$unit relies on $text ($role) at $file:$number, and that file has changed since it was verified")
        end
    end
    return problems
end
