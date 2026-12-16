# Working on VJL

VJL turns Julia functions and their contracts into a Lean statement, `Claims`, and accepts
a proof of it only after the Lean kernel replays it. Read [README.md](README.md) and `docs/` for how
it is used and [TRUST.md](TRUST.md) for what a verdict means.

A wrong `verified` verdict must never happen. Every other failure (a rejected correct
proof, a slow check, an unsupported program) can be fixed later.

## Rules

* Julia sources and their annotations are trusted input written by people. Proof files are
  untrusted. A program never contains Lean.
* The meaning of a contract is set by the project owner. Do not change it on your own.
* When the compiler cannot translate something faithfully, it raises `unsupported(...)`.
  It never guesses.
* Never weaken a check to make a test pass. A case in `test/rejected/` that verifies is a
  soundness bug.
* Fix soundness gaps in the tool. TRUST.md lists assumptions and refusals, not bugs.
* Trusted code stays small and plain: `compiler/src/`, `lean/Vjl/Model/`,
  `lean/VjlCheck.lean`. Cleverness belongs in `lean/Vjl/Proof/`, which the kernel checks.
* `lean/Vjl` imports only Lean core and stays general. Proof files and `proofs/` may
  import Mathlib.
* No comments in code, because their lifespan is too short. Explanations go in the docs.
* Use `lia`, not `omega`, in Lean proofs. In obligation proofs use `vjl_lia`, which keeps
  only the facts that bear on the goal; plain `lia` is slow in their large contexts.
* Name types that exist only for contracts with a `Vjl` prefix (`VjlReal`).

## Commands

| Task | Command |
| --- | --- |
| Build | `lake build Vjl Vjl:shared Vjl.Proof.Logic vjl-check vjl-export` |
| Quick tests | `julia test/run.jl` |
| All tests | `julia test/run.jl --full` |
| Some tests | `julia test/run.jl Find rejected/Sorry tactics conformance` |
| Install test dependencies | `scripts/install.sh --with-nemo --with-hecke` |
| Generated Lean of all programs | `julia --project=compiler test/snapshot.jl DIR` |
| Refresh primitive catalogs | `julia --project=compiler test/primitive_evidence.jl --record` |
| Re-record the library receipt | `julia --project=compiler test/lean_library.jl --record` |
| Verdict benchmarks | `julia test/perf.jl --verdict` |
| Proof times against `test/perf.tsv` | `julia test/perf.jl [NAME] [--update]` |
| Check one proof module | `vjl check X.jl X.lean --module M` |
| Verify a package | `vjl verify --package DIR` (after `Pkg.instantiate()` in `DIR`) |

Run the quick suite after every change, and the full suite before merging into `main`. The
quick suite leaves out `test/scale` and the tests listed in `SLOW` in `test/run.jl`, each of
which takes about two minutes or more; it keeps every case in `test/rejected/`. Naming a test
runs it in either suite. A run uses one job per core, or per 4 GiB of memory if that is
fewer; `VJL_JOBS` sets the number.

After changing anything under `lean/Vjl/`, re-record the library receipt in
`compiler/lean-library/`. Without a matching receipt every verdict rebuilds the library
and says so, and CI fails.
Compiled modules store linter messages, so leave no warnings in `lean/Vjl/`. After
changing primitives or examples, refresh the catalogs.

## The compiler

`compiler/src/` compiles each function in three passes over one `Lowering`:
`analysis.jl` decides what each statement means, `lower.jl` produces instructions as data,
and `layout.jl` resolves branch targets to program counters. `emit.jl` renders Lean only
at the end. Never decide anything by inspecting rendered Lean.

A selected primitive is a `PrimOp`: an operation and its parameters, chosen from the
tables in `primitives.jl`. Lowering, dispatch evidence and coverage all consume it.

A refactor must leave `test/snapshot.jl` output identical under `diff -r`.

### Adding a primitive

1. Add a `PrimTag` in `lean/Vjl/Model/IR.lean`, its execution in `Prim.lean`, and its
   selection in `compiler/src/primitives.jl`. Read the Julia method's source; model the
   heap on return and on each exception it raises. Leave operands you have not modelled
   unsupported.
2. Add differential cases in `test/conformance/`, including the exceptions.
3. Add its symbolic rule in `lean/Vjl/Proof/Logic/Sym.lean` and the rule's proof under
   `Logic/Sound/Primitives/`.
4. Refresh the catalogs.

### Adding a contract feature

Start from what a caller needs to state, and write the smallest example in the existing
language. Add syntax only for what types, operations and binders cannot express. Add the
case in `compiler/src/spec.jl` and in `test/contracts/cases.jl`, with inputs where the
expression is true, false and undefined.

### Arrays

Keep apart an array's header, its length, the storage it addresses, and the mutable values
in its cells. The compiler records which storage a function can write or resize. Distinct
headers, element types or addresses do not rule out shared storage. Test a mutation
through a second header and through an ordinary caller.

## The proof layer

`seg` in `lean/Vjl/Proof/Logic/` computes verification conditions, and the kernel theorem
`SVC.sound` proves they imply `Claims`. The soundness proofs contain no `sorry`. Public
tactics are assembled from the stages in `Logic/Stage/`; each stage has a test in
`test/tactics/`, and a stage changes only together with its test.

Automation is bounded (`vjl.closeBudget`, `vjl.routeBudget`, `vjl.omegaBudget`) and must
fail fast. A goal that exhausts the budget needs a lemma or an explicit step, not a larger
budget.

`test/scale` holds programs at the sizes that broke large proofs: 20 array arguments, 40
integer atoms in one goal, large literals among other facts, and 351 obligations in one
function. Each proof caps its heartbeats at about twice what it uses, so a slowdown fails
the full suite on any machine; `julia test/perf.jl scale/` compares their times with
`test/perf.tsv`. After a speedup, lower the cap and record the times.

## Writing proofs

1. Put everything the function promises into its Julia contract first. Read the generated
   `Claims` with `vjl emit` and check that a wrong result would violate it.
2. Run `vjl verify`. Most functions need no proof file. Otherwise read the goals with
   `vjl check`, start a file with `vjl proof X.jl > X.lean`, and add invariants with
   `vjl_loop` and helper summaries with `vjl_spec`.
3. Finish with `theorem verified : Claims := by vjl_verify [lemmas] for f [lemmas]` and
   one `case` per remaining goal.

Conventions:

* State invariants as Lean `structure`s of named facts over the live variables.
* Refer to variables by their Julia names, never by hypothesis numbers.
* Write in the algorithm's vocabulary: `IntTy.i64.max`, `IntTy.i64.InRange x`, `2^k`.
* Prove what the claims need, and look in Lean core and Mathlib before adding a definition
  or an induction.
* For a numerical routine, write a Lean model of its actual operations, in order and with
  rounding. Prove once that the function returns the model's result, then prove the
  model's error bound, and pass it as `vjl_verify for f [accuracy]`. Samples and tables of
  outputs never prove an error bound.
* Prove execution from the loop invariant. Running the interpreter on concrete inputs is a
  last resort.
* Array proofs must account for Julia's real sizes: element stride, offsets, unused
  capacity and the capacity growth reserves.

Where proofs live:

* Laws about a model type go beside it in `lean/Vjl/Proof/`.
* Mathematics shared by several examples goes in `proofs/`, as an interface around the
  value passed between computations, tested by a second use.
* An algorithm's model, invariants and constants stay with its example.

When a proof is slow, find the step with `VJL_TIMING=1` and fix it there. Report a speedup
with measured times under the same toolchain and load. Before deleting a theorem, check
that nothing uses it: the verdict, tactics, simp sets and other examples.
