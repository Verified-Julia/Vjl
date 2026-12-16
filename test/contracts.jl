# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

using VJL

const ROOT = normpath(joinpath(@__DIR__, ".."))
const LEAN_SECONDS = 1800
const LAZY_MILLISECONDS = 10_000

function lean_literal(x)
    x isa Bool && return string(x)
    x isa Float64 && return "(Vjl.Binary64.ofBits $(reinterpret(UInt64, x)))"
    x isa Integer && return "($x : Int)"
    VJL.matrix_type(typeof(x)) && return "(Vjl.MatrixValue.mk $(size(x, 1)) $(size(x, 2)) $(lean_literal(vec(x))))"
    x isa Vector && return "([$(join(map(lean_literal, x), ", "))] : $(VJL.rep(typeof(x))))"
    x isa Tuple && return "(" * join(map(lean_literal, x), ", ") * ")"
    x isa Dict && return "([$(join(("(($k : Int), ($v : Int))" for (k, v) in sort!(collect(x); by = first)), ", "))] : Vjl.IntDict.Entries)"
    T = typeof(x)
    fs = [getfield(x, i) for i in 1:fieldcount(T)]
    return length(fs) == 1 ? lean_literal(fs[1]) : "(" * join(map(lean_literal, fs), ", ") * ")"
end

function julia_value(mod, ex, bindings)
    expected = Base.invokelatest(getglobal, mod, :EXPECTED)
    ex = get(expected, ex, ex)
    letex = Expr(:let, Expr(:block, (:($k = $(QuoteNode(v))) for (k, v) in bindings)...), ex)
    try
        r = Core.eval(mod, letex)
        r === :undefined && return :throws
        r isa Bool || return :nonbool
        return r
    catch
        return :throws
    end
end

function check_float_literals(io, ctx)
    for (word, spelling) in (
        (0x0000000000000000, "(Vjl.Binary64.zero false)"),
        (0x8000000000000000, "(Vjl.Binary64.zero true)"),
        (0x7ff0000000000000, "(Vjl.Binary64.infinity false)"),
        (0xfff0000000000000, "(Vjl.Binary64.infinity true)"),
        (0x7ff8000000000000, "Vjl.Binary64.nan"),
        (0x7ff0000000000001, "(Vjl.Binary64.ofBits 0x7ff0000000000001)"),
        (0xfff8000000000000, "(Vjl.Binary64.ofBits 0xfff8000000000000)"),
        (0x7ff800000000f00d, "(Vjl.Binary64.ofBits 0x7ff800000000f00d)"),
        (0x0000000000000001, "(Vjl.Binary64.ofBits 0x0000000000000001)"))
        x = reinterpret(Float64, word)
        t = Base.invokelatest(VJL.value, VJL.SpecEnv(ctx), x)
        t.lean == spelling || error("contract literal for $word: $(t.lean)")
        VJL.content_literal(x) == spelling || error("witness literal for $word")
        VJL.runtime_value(ctx, x, String[]) == VJL.constval(ctx, x) == "(.float $spelling)" ||
            error("runtime literal for $word")
        println(io, "example : ($spelling).toBits = $word := rfl")
        println(io, "example : (Contract.Expr.denote $(t.syntax)).value = $spelling := rfl")
    end
    neginf = Base.invokelatest(VJL.value, VJL.SpecEnv(ctx), :(-Inf))
    neginf.lean == "(Vjl.Binary64.infinity true)" || error("contract presentation of -Inf: $(neginf.lean)")
    println(io, "example : (Contract.Expr.denote $(neginf.syntax)).value = $(neginf.lean) := rfl")
    posinf = Base.invokelatest(VJL.value, VJL.SpecEnv(ctx), :(+Inf))
    posinf.lean == "(Vjl.Binary64.infinity false)" || error("contract presentation of +Inf: $(posinf.lean)")
    println(io, "example : (Contract.Expr.denote $(posinf.syntax)).value = $(posinf.lean) := rfl")
    env = VJL.SpecEnv(ctx)
    env.vars[:x] = VJL.contract_variable(Float64, "x")
    c = Base.invokelatest(VJL.cond, env, :(isequal(x, -Inf) || x < -0.0))
    println(io, "example (x : Binary64) : (Contract.Expr.denote $(c.syntax)).Holds ↔ $(c.t) := by vjl_contract_semantics")
end

function check_real_additions(io, ctx)
    env = VJL.SpecEnv(ctx)
    for arg in (:a, :b)
        env.vars[arg] = VJL.contract_variable(Float64, string(arg))
    end
    rounded = Base.invokelatest(VJL.value, env, :(VjlReal(a + b)))
    exact = Base.invokelatest(VJL.value, env, :(VjlReal(a) + VjlReal(b)))
    println(io, "example (a b : Binary64) : (Contract.Expr.denote $(rounded.syntax)).value = ",
            "(((a.add b).toRat : ℚ) : ℝ) := rfl")
    println(io, "example (a b : Binary64) : (Contract.Expr.denote $(exact.syntax)).value = ",
            "(a.toRat : ℝ) + (b.toRat : ℝ) := rfl")
end

function check_guarded_division(io, ctx)
    env = VJL.SpecEnv(ctx)
    env.vars[:x] = VJL.contract_variable(Int64, "x")
    guarded = Base.invokelatest(VJL.cond, env, :(x == 0 || 1 ÷ x == 1))
    eager = Base.invokelatest(VJL.cond, env, :((x == 0) | (1 ÷ x == 1)))
    reduce(op) = "simp [Contract.Expr.denote, Contract.Outcome.$op, " *
             "Contract.Outcome.bind, Contract.Outcome.checked, Contract.Outcome.pure, " *
             "Contract.Outcome.Holds, Contract.IntOp.apply, h]"
    println(io, "example (x : Int) : (Contract.Expr.denote $(guarded.syntax)).defined := by\n",
            "  by_cases h : x = 0 <;> $(reduce(:branch))")
    println(io, "example (x : Int) : (Contract.Expr.denote $(eager.syntax)).defined ↔ x ≠ 0 := by\n",
            "  by_cases h : x = 0 <;> $(reduce(:truthValue))")
end

function check_branch_locations(mod)
    spec = only(s for s in VJL.read_contracts(mod, m -> m === mod).specs if s.name === :bucket)
    branch = spec.body
    lines = Int[]
    while branch isa Expr && branch.head in (:if, :elseif)
        arm = branch.args[2]
        at = first(a for a in arm.args if a isa LineNumberNode)
        endswith(string(at.file), "cases.jl") || error("lost source file in @spec bucket")
        push!(lines, at.line)
        branch = branch.args[3]
    end
    length(lines) == 3 && issorted(lines) && allunique(lines) || error("lost @spec elseif source locations")
end

function check_reals(mod)
    ctx = Base.invokelatest(VJL.Context, mod)
    cases = Base.invokelatest(getglobal, mod, :REAL_CASES)
    statements = String[]
    for (ex, expected) in cases
        expr = Base.invokelatest(VJL.cond, VJL.SpecEnv(ctx), ex)
        outcome = "(Contract.Expr.denote $(expr.syntax))"
        push!(statements, expected === true ? "$outcome.Holds" :
                          expected === false ? "$outcome.Refutes" : "¬ $outcome.defined")
    end
    mktempdir() do dir
        file = joinpath(dir, "RealContracts.lean")
        open(file, "w") do io
            print(io, read(joinpath(@__DIR__, "contracts", "RealChecks.lean"), String))
            check_real_additions(io, ctx)
            foreach(t -> print(io, t), ctx.specdef_text)
            println(io, "attribute [local simp] Specs.exact_square")
            for statement in statements
                println(io, "example : $statement := by check_real")
            end
        end
        proc = run(ignorestatus(Cmd(`lake env lean $file`; dir = ROOT)))
        success(proc) && println("contracts: ", length(statements), " exact-real cases proved")
        return success(proc)
    end
end

function check_totality(mod, ctx)
    ok = true
    for (names, partial) in ((:TOTAL_SPECS, false), (:PARTIAL_SPECS, true))
        for name in Base.invokelatest(getglobal, mod, names)
            defs = [d for (k, d) in ctx.specdefs if k isa Tuple && first(k) isa VJL.SpecFun && first(k).name === name]
            isempty(defs) && (println("  totality: $name was never compiled"); ok = false; continue)
            any(d -> d.ok, defs) == partial || (println("  totality: $name ", partial ? "has no condition" : "keeps a condition"); ok = false)
        end
    end
    return ok
end

function main()
    mod = VJL.load_program(joinpath(@__DIR__, "contracts", "cases.jl"))
    check_branch_locations(mod)
    ctx = Base.invokelatest(VJL.Context, mod)
    for (ex, spelling) in ((:(typemin(Int128)), "IntTy.i128.min"), (:(typemax(UInt64)), "IntTy.u64.max"),
                           (:(big(2)^1024 - big(2)^970), "(((2 : Int) ^ 1024) - ((2 : Int) ^ 970))"))
        t = Base.invokelatest(VJL.value, VJL.SpecEnv(ctx), ex)
        t.lean == spelling || error("contract presentation of $ex: $(t.lean)")
    end
    for (scope, ex, reason) in Base.invokelatest(getglobal, mod, :REJECTED_EXPRS)
        env = VJL.SpecEnv(Base.invokelatest(VJL.Context, scope))
        try
            Base.invokelatest(VJL.cond, env, ex)
            error("accepted an unsupported contract expression: $ex")
        catch e
            e isa VJL.Unsupported && occursin(reason, e.msg) || rethrow()
        end
    end
    skipped = String[]
    checks = collect_checks(mod, ctx, Base.invokelatest(getglobal, mod, :EXPRS), skipped)
    lazy = collect_checks(mod, ctx, Base.invokelatest(getglobal, mod, :LAZY_EXPRS), skipped)
    io = IOBuffer()
    println(io, "import Vjl\nopen Vjl\nset_option maxRecDepth 100000\n")
    check_float_literals(io, ctx)
    check_guarded_division(io, ctx)
    foreach(t -> print(io, t), ctx.specdef_text)
    batches = collect(Iterators.partition(checks, 25))
    for (k, chunk) in enumerate([batches; [lazy]])
        trees = String[]
        for (j, (_, _, tree, _)) in enumerate(chunk)
            push!(trees, "tree$(k)_$j")
            println(io, "abbrev tree$(k)_$j : Contract.Expr Id Bool :=\n  $tree")
        end
        println(io, "theorem runs$k : ", join(("Contract.Expr.Runs $t" for t in trees), " ∧ "), " := by vjl_runs")
        println(io, "def results$k : List (Option Bool) := [\n  ", join(("Contract.Expr.run $t" for t in trees), ",\n  "), "]")
        if k <= length(batches)
            println(io, "#eval results$k.forM fun r => IO.println (r.elim \"undefined\" toString)")
        else
            println(io, "#eval show IO Unit from do\n  let start ← IO.monoMsNow\n  results$k.forM fun r => IO.println (r.elim \"undefined\" toString)\n",
                    "  IO.println s!\"lazy batch: {(← IO.monoMsNow) - start} ms\"")
        end
    end
    compiled, lines = mktempdir() do dir
        file = joinpath(dir, "Contracts.lean")
        write(file, String(take!(io)))
        out = IOBuffer()
        process = run(pipeline(ignorestatus(Cmd(`lake env lean $file`; dir = ROOT)); stdout = out, stderr = out); wait = false)
        deadline = time() + LEAN_SECONDS
        while process_running(process) && time() < deadline
            sleep(0.5)
        end
        if process_running(process)
            kill(process)
            wait(process)
            println("  Lean did not finish within $LEAN_SECONDS s")
            return false, String[]
        end
        success(process), split(strip(String(take!(out))), '\n')
    end
    verdicts = ("true", "false", "undefined")
    lazy_ms = [parse(Int, m[1]) for m in (match(r"^lazy batch: (\d+) ms$", l) for l in lines) if m !== nothing]
    other = filter(l -> !(l in verdicts) && !occursin(r"^lazy batch: ", l), lines)
    foreach(l -> println("  lean: ", l), other[1:min(end, 20)])
    lines = filter(in(verdicts), lines)
    foreach(s -> println("  unsupported: ", s), unique(skipped))
    checks = [checks; lazy]
    if length(lines) != length(checks)
        println("  Lean printed $(length(lines)) results for $(length(checks)) checks")
        foreach(l -> println("    ", l), lines[1:min(end, 10)])
        return 1
    end
    slow = length(lazy_ms) != 1 || only(lazy_ms) > LAZY_MILLISECONDS
    slow && println("  the guarded batch took $(lazy_ms) ms, more than $LAZY_MILLISECONDS ms")
    bad = 0
    for ((ex, bindings, _, expected), line) in zip(checks, lines)
        want = expected === :throws ? "undefined" : string(expected)
        line == want && continue
        bad += 1
        bad <= 15 && println("  $ex with $(join(("$k = $v" for (k, v) in bindings), ", ")):\n    Julia: $expected\n    Lean: $line")
    end
    println("contracts: $(length(checks) - bad)/$(length(checks)) agree, guarded batch in $(join(lazy_ms, ", ")) ms")
    reals = check_reals(mod)
    totality = check_totality(mod, ctx)
    return compiled && bad == 0 && !slow && isempty(skipped) && reals && totality ? 0 : 1
end

function collect_checks(mod, ctx, exprs, skipped)
    ints = Base.invokelatest(getglobal, mod, :I)
    vecs = Base.invokelatest(getglobal, mod, :V)
    checks = Tuple{Any,Any,String,Any}[]
    for ex in exprs
        syms = VJL.free_symbols(ex)
        domains = Any[]
        :x in syms && push!(domains, :x => ints)
        :y in syms && push!(domains, :y => ints)
        :v in syms && push!(domains, :v => vecs)
        :A in syms && push!(domains, :A => [reshape(Int64[], 0, 3), reshape(Int64[], 2, 0), reshape(Int64[1, 2], 2, 1), reshape(collect(Int64, 1:6), 2, 3)])
        :z in syms && push!(domains, :z => [-Inf, -4.0, -0.0, 0.0, nextfloat(0.0), 1.0, Inf, NaN])
        :s in syms && push!(domains, :s => Base.invokelatest(getglobal, mod, :S))
        :t in syms && push!(domains, :t => Base.invokelatest(getglobal, mod, :TV))
        :u in syms && push!(domains, :u => Base.invokelatest(getglobal, mod, :U))
        :b in syms && push!(domains, :b => Base.invokelatest(getglobal, mod, :B))
        :c in syms && push!(domains, :c => Base.invokelatest(getglobal, mod, :C))
        :w in syms && push!(domains, :w => Base.invokelatest(getglobal, mod, :W))
        :q in syms && push!(domains, :q => Base.invokelatest(getglobal, mod, :Q))
        :m in syms && push!(domains, :m => Base.invokelatest(getglobal, mod, :M))
        :p in syms && push!(domains, :p => Base.invokelatest(getglobal, mod, :P))
        :h in syms && push!(domains, :h => Base.invokelatest(getglobal, mod, :H))
        combos = isempty(domains) ? [()] : Iterators.product((last(d) for d in domains)...)
        for combo in combos
            bindings = [first(d) => val for (d, val) in zip(domains, combo)]
            expected = julia_value(mod, ex, bindings)
            expected === :nonbool && error("$ex is not a Bool")
            env = VJL.SpecEnv(ctx)
            for (k, val) in bindings
                env.vars[k] = VJL.contract_variable(typeof(val), lean_literal(val))
                VJL.nested_view(ctx, typeof(val)) === nothing || push!(env.deep, lean_literal(val))
                VJL.typable(typeof(val)) && (env.typed[lean_literal(val)] = typeof(val))
            end
            c = try
                Base.invokelatest(VJL.cond, env, ex)
            catch e
                e isa VJL.Unsupported || rethrow()
                push!(skipped, "$ex: $(e.msg)")
                break
            end
            push!(checks, (ex, bindings, c.syntax, expected))
        end
    end
    return checks
end

exit(main())
