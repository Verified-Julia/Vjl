# Proofs

When automation leaves goals open, `verify` prints each one with its hypotheses and its
name. For `add(a, b) = a + b` with `@ensures result == a + b`, the open goal
`add.entry.overflow.add(a,b)` asks for `IntTy.i64.InRange (a + b)`, and
`@requires typemin(Int64) <= a + b <= typemax(Int64)` closes it.

## Goal names

Goals are named `function.segment.kind` followed by the site of the obligation, where the
segment is `entry` or `loopN`. The site of a `pre` or `variant` is the callee, of an `inv`
or `measure` the loop, and otherwise the operation and up to three variables it involves
(or its literals when it involves none): `f.loop1.bounds.buf[i]`,
`f.entry.overflow.add(i,j)`, `f.entry.convert.u8(x)`, `f.entry.alloc(n)`, and
`f.entry.post(status)` for a return of `status`. Only obligations with the same site are
numbered (`f.entry.overflow.add(i).2`), so a name survives edits elsewhere in the
function, edits to other functions and moved lines. The goal also mentions the source
line of the operation, as in `@L3`. Each goal carries a second, older name in its tag, in
which repeats of a kind are numbered in order of appearance (`f.entry.overflow.3`); `case`
accepts both, but the older one moves when an obligation of the same kind is added before
it. `julia scripts/case_names.jl X.jl X.lean` rewrites the cases of a proof and its local
modules to site names. A case that starts with `show Obl _ _ (...)` fails at its first
line when an edit moves its name to another obligation.

| Kind | The goal says |
| --- | --- |
| `overflow` | Signed machine arithmetic does not wrap. `vjl_wrapping f` in a proof file drops these goals for `f` and lets its arithmetic wrap. |
| `bounds` | An index is in range. |
| `alloc` | An allocation size is nonnegative. |
| `div`, `convert`, `domain` | A divisor is nonzero, a conversion fits, an exponent is nonnegative. |
| `pre` | A callee's precondition holds. |
| `inv` | A loop invariant holds on entry and is preserved. |
| `frame` | The facts a loop head keeps from before the loop hold on entry and are preserved; `vjl_vc` proves them by hypothesis. |
| `measure`, `variant` | A measure decreases. |
| `post` | The postcondition holds. |
| `alias`, `fresh`, `modifies` | Objects are distinct; only permitted state changed. |
| `param` | At a loop head, a parameter still has its value on entry. |
| `cond` | A branch condition that keeps the path away from an exception that escapes. |
| `unsupported`, `fuel` | The path cannot be taken: it reaches a step the model does not support or a resource exception it cannot resume, or it is longer than obligation generation follows. |

## Reading goals

In goals, integers are `Int` and a vector `v` is a list with an identity `v_ref`.
`lean/Vjl/Proof/Index.lean` defines the notation for reading and writing one-based list
elements and its laws, including those for prefixes `xs.take n.toNat`, suffixes and slices.
Other modules of `lean/Vjl/Proof/` state general facts that a proof need not prove again:

| Module | Laws |
| --- | --- |
| `Tabulate` | `Tabulates a lo hi f` says `a⟦t + 1⟧ = f t` for `lo ≤ t < hi`. Laws for a write (`set`, `set_outside`), filling the next position (`extend`), a fill or strided fill that replaces one function by another (`fill`, `stride`, `stride_mod`), a table that is a function of another table (`mirror`), `push`, `map`, `take`, and the list it determines (`eq_map_irange`, `ext`). |
| `Bitwise` | Machine operations as arithmetic: `x & (2^k - 1)` is `x % 2^k` (`BitOp.and_mask`), `x >> n` is `x / 2^n` (`BitOp.lshr_eq`, `BitOp.ashr_eq`), `x << n` is `x * 2^n` (`BitOp.shl_eq`, `BitOp.shl_one`), a disjoint `x \| y` is `x + y` (`BitOp.or_eq_add`), and bounds on powers of two (`two_pow_le_two_pow`, `two_pow_toNat_le`). Their side conditions are linear, such as `n < t.bits`, `k ≤ t.width` (63 for `Int64`) and `x ≤ t.max`. |
| `BitStream` | A byte vector read as a little-endian bit stream, `streamBits d p n`: splitting, masking and shifting a window of it, a prefix of the input, bits past its end, and refilling a word (`or_shl_streamBits`). It is not imported by default. |

`examples/basics/StrideFill.lean` uses `Tabulates` and the bit laws for a strided table fill.

Each supported operation (see [Supported Julia](../README.md#supported-julia)) has a
symbolic rule, so its result appears in the goals in the
words of the contracts: `sum(v)` as `v.sum`, `reverse(v)` as `v.reverse`, `x in v` as
`x ∈ v`, `a == b` on integer vectors as `a = b`, `first(v)` and `last(v)` as `v⟦1⟧` and
`v⟦v.length⟧` with a `bounds` obligation, and `length(s)` of a string as `strChars 0 s`.
`maximum(v)` and `minimum(v)` give a fresh value with the facts `maximum_mem` and
`maximum_bound` (`minimum_mem`, `minimum_bound`) and a `bounds` obligation that `v` is not
empty. A signed `sum`, a range's `length` and a string's `length` carry an `overflow`
obligation; an unsigned `sum` wraps. `Vector{T}(undef, n)` with `BigInt`, `String` or
struct elements has no rule: its cells hold `#undef`, which the symbolic state of a vector
cannot represent, so a function that allocates one leaves an `unsupported` goal.

## Hypothesis names

Hypotheses are named after what they state: range facts `x_range`, `v_len` and `v_elems`;
the precondition `pre`, or `pre₁`, `pre₂`, ... for its conjuncts; a loop invariant `inv`
or `inv₁`, ...; a callee's postcondition after the callee, as `fill!_post` or
`fill!_post₁`, .... In a loop segment, the facts kept from before the loop are `x_def` for
the value a variable had there, `before`, or `before₁`, ... for branch conditions, a
callee's postcondition by its own name, and `outer`, or `outer₁`, ... for an enclosing
loop's invariant. A hypothesis never takes a variable's name: next to a variable `inv`,
the invariant is `inv_1`. In a loop segment the entry value of a parameter `x` is `x`, or
`old_x` when the function modifies `x`, exactly as the invariant names it, and the current
value of a reassigned parameter is `x_2`; `#vjl_hint f` lists the names. A value after a
call is named after the callee's parameter (`x'`). When a goal shows two values with one
name, the older value and its facts get a suffix (`x'_1`, `x'_1_len`, `fill!_post_1`).
Branch conditions are anonymous. A Boolean condition appears as the proposition, never as
`decide p = true`. `julia scripts/hyp_names.jl X.jl X.lean` rewrites a proof that fetches
hypotheses by statement, `have h : T := by with_reducible assumption`, to use these names.

## Proof files

A proof file is ordinary Lean and is not trusted. Start one from the automatic proof:

```sh
vjl proof X.jl > X.lean
vjl check X.jl X.lean
vjl verify X.jl X.lean
```

```lean
import Gen.X
import Vjl.Proof.Logic.Verify
open Vjl Vjl.Logic
namespace X

structure Inv (n i acc : Int) : Prop where
  bound : i <= n + 1
  sum : acc = (i - 1) * i / 2

vjl_loop f.loop1
  invariant Inv n i acc
  decreasing n - i
vjl_program

theorem verified : Claims := by
  vjl_verify [sum_step] for f [sum_closed]
  case f.loop1.inv.loop1.sum => ...
end X
```

| Declaration | Meaning |
| --- | --- |
| `vjl_spec f` | Use a helper's contract at its call sites. `requires ... ensures ...` gives one to a helper without a contract; recursion adds `decreasing m`. `modifies x apart G x` permits writes to `x`, distinct from `G`; `distinct x y z` makes every listed pair distinct. `returns (a, b)` names the components of a returned tuple in `ensures` and in goals. `ghost (g : T)` adds a parameter for the proof only: callers prove `∃ g, R` for the `requires` `R` and receive `∀ g, R → E`. |
| `vjl_loop f.loopN invariant I decreasing m` | A loop invariant and measure. `fresh x`: `x` was allocated in this call. `apart x y`, `distinct x y z`: they are distinct objects. A parameter `x` is also `old_x`. With ghosts, `I` must hold for every ghost value that satisfies `requires`. |
| `vjl_scan_loop f.loopN over xs at i invariant fun seen => P` | An invariant about the processed prefix of `xs`. Close it with `vjl_scan`. |
| `vjl_model f => M` | Show the `@spec` function `f` as the Lean function `M` in goals. Adds one goal, `f.model`: `f x = M x` (`↔` for a predicate), and `f x` is defined, for every `x` that meets the invariants of `f`'s argument types and the `@requires` of `f`. `requires P` assumes `P` instead (`requires True`: nothing). Prove it in a `case`, or with `by tac` at the end of the command. Name a signature, as in `Specs.f.vec_u8`, when `f` has several. |
| `vjl_program` | Assemble the rest from the contracts. |
| `vjl_spec_cases f` | For a definition whose body is an `if`, add `f.if_pos` and `f.if_neg`. |

| Tactic | Use |
| --- | --- |
| `vjl_verify [ls] for f [ls']` | Prove `Claims`, leaving named goals for `case`. A theorem `f.ensures x (model x)` in `ls'` discharges a postcondition. If it runs out of heartbeats, it warns and leaves the top-level claims as goals instead. `vjl_verify grind`, which `vjl proof` writes, also tries `grind` on the goals the rest leaves open. |
| `vjl_vc` | One goal per obligation. |
| `vjl_unfold` | Split invariant structures into named fields, and rewrite with the `vjl_model` equations. |
| `vjl_close2 [ls]` | Close one goal by assumption, simplification, bounds, `omega` or the arithmetic router. A conjunction or invariant structure in an `inv`, `post` or `pre` goal is closed field by field; if any field stays open, the goal stays as it was. |
| `vjl_auto2 [ls]` | `vjl_vc`, then `vjl_unfold` and `vjl_close2` without the arithmetic router on every goal. A goal that needs the router stays open for `vjl_close2`. |
| `vjl_auto2 keep [ls]` | `vjl_vc`, then `vjl_close2` without the router on every goal. A goal it cannot close stays exactly as `vjl_vc` left it, so a proof written after `vjl_vc` keeps working. |
| `vjl_bits` | Rewrite machine bit operations to arithmetic where their operands are in range: `(x >> k) & 255` to `x / 2 ^ k % 256`, `x & m` with `m = 2 ^ k - 1` to `x % 2 ^ k`, `1 << k` to `2 ^ k`, a conversion of an in-range value to the value. The closer does this itself when its first attempt fails. |
| `vjl_scan [ls]` | Discharge the steps of a `vjl_scan_loop`. |
| `vjl_arith [facts]` | The arithmetic router on one integer goal. |
| `vjl_lia [facts]` | `lia` on `facts`, the arithmetic hypotheses without variables, and the arithmetic hypotheses that share variables with the goal or with `facts`, with range facts and `toNat` unfolded. A conjunction contributes its arithmetic parts. If `lia` fails on these, it tries again with every arithmetic hypothesis, up to 64, within the automation budget, so a contradiction among variables the goal does not mention is found. |
| `vjl_at "prefix" => tac` | Run `tac` on every goal whose name starts with `prefix`. |
| `vjl_if h` | Rewrite the `if` decided by `h : c` or `h : ¬c`, whatever its `Decidable` instance. |
| `vjl_witness [ls]` | Close a `Satisfiable`, `Realizable` or `Defined` goal. |
| `vjl_models` | Rewrite the goal and its hypotheses with the `vjl_model` equations. |

## Automation and checking

Automation has a fixed budget per goal, `vjl.closeBudget` thousand heartbeats. A goal that
exceeds it needs a lemma, not more time. Its `omega` calls also stop after `vjl.omegaBudget` case splits
and Fourier-Motzkin constraints. Obligation generation is bounded too
(`vjl.vcFallbackBudget`); a message names the term it could not reduce. An attempt to close
a goal that runs out of its budget or the maximum recursion depth leaves the goal open.
When `vjl_auto2` fails with an error on a goal, it warns and leaves the goal open; if it
failed while splitting the goal, the goal stays whole and its parts have no `case` tags.
Each obligation that the automation or a `case` closes becomes a theorem named after it
(`X.verified.vjl.«f.entry.post»` in `theorem verified` of `namespace X`), which the kernel checks on its own: `vjl check` reports a
proof the kernel rejects with the goal's name, and so does the verdict. A `case` for a
goal the automation has already closed only warns, so a proof keeps working when the
automation gets stronger. A proof may import modules beside it and shared modules from
`proofs/`; the checker replays them too. `Compositions.lean` and `PointCount.lean` in
`examples/algorithms/` and `examples/Nemo/Convolution.lean` are good models.

`vjl check` keeps the build of the generated module and of each proof module that compiles,
and rebuilds a module only when its text, an import or the program changes. A module is
built in the sandbox, which can read the kept builds but write only the new one. `--module M`
checks `M`, named as in `import` or by its file, against the builds of its imports, as in
`vjl check examples/algorithms/IsometryBacktrack.jl examples/algorithms/IsometryBacktrack.lean --module IsometryBacktrack.Lattice`.
Messages appear as each goal is elaborated. `vjl check` and a rejected verdict show the first error
of each goal, then the number of errors by module and kind; they leave out deprecation
warnings and linter output, which never fail a proof. `vjl check --all` shows every message.

## Models of spec functions

A `@spec` function is written for the reader of the contract: Julia with guards and a domain,
`fld` and `mod`, recursion over positions. When several goals need facts about it, write a
Lean model that is convenient to reason about, such as a fold over a list, a function into
`Nat` or a Mathlib object, and declare it with `vjl_model`. The equation is proved once,
usually by induction along the spec's recursion. `vjl_verify`, `vjl_auto2` and `vjl_unfold`
then show the model wherever a goal, a precondition, an invariant or a callee's
postcondition mentions the spec function, and goals that only ask for its definedness
disappear. Write invariants and helper contracts in terms of the model as well. An
occurrence whose arguments cannot be shown to meet the hypotheses keeps the spec
function. The goal of a model may use the models declared before it: in its proof,
`vjl_models` rewrites with them. An equation left as a `case` is available inside
`vjl_verify`; a separate `f.proof` theorem needs the `by` form. The equation is a theorem
the kernel checks, so a wrong model leaves its goal open and the verdict rejected.
`test/tactics/SpecModel.lean` shows both forms.

## Contracts that make proofs short

* State the range of a status result, as in `result = 0 ∨ result = -1`. A caller that
  tests `status < 0` otherwise has to consider every other value. `vjl_spec` warns when a
  helper returns only literals that its postcondition does not mention.
* A loop head keeps, besides the precondition and the invariant, what was established
  before the loop about the values the loop does not change: the value of a local the
  loop never assigns (`lim_def : lim = ↑old_buf.length`), the contents of an argument it
  does not write (`sorted_def : sorted = old_sorted`), and the branch conditions, callee
  postconditions and enclosing loop invariants that concern only such values and the
  arguments' entry values (`before₁`, `before₂`, ..., a callee's `f_post`, `outer₁`, ...).
  A postcondition about a returned tuple is kept in terms of the variables its parts were
  assigned to: after `a, b = f(n)`, `f_post₁ : a = n`. `#vjl_frame f.loopN` lists them.
  A fact about a variable or array the loop changes is not kept; state it in the
  invariant. `set_option vjl.loopFrames false` before `vjl_program` keeps only the
  precondition and the invariant.
* The measure of an inner loop must be below the outer one when the inner loop starts.
  Measures compare lexicographically, and a longer list with the same prefix is smaller,
  so start the inner measure with the outer one, then a constant that decreases in
  program order: `tb + 1 - l, 3` outside, `tb + 1 - l, 2, c` and
  `tb + 1 - l, 2, c, 1, l - k` inside.
* Shift by an unsigned amount (`x << 0x08`, `x >> (n % UInt8)`). A signed amount lowers
  to a branch on its sign. Its negative branch disappears when the amount is a literal or
  masked (`n & 63`); otherwise it remains an obligation.
