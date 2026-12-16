# VJL gaps found while verifying Inflate

None of these lets a wrong program verify. Each one either rejects correct code or makes
a correct proof needlessly hard. They are numbered in the order they were found. Gaps that
were closed completely were removed from this file in commit 6020712; the other notes in
this directory still cite them by number. Timings were measured on one test machine when
each gap was fixed; an audit on 11 December 2026 re-ran every fix and its tests but not all
of the timings.

## 5. Definedness is never simplified

`.ok` is built syntactically, and conditions that always hold are kept:

* the condition for `div(p, 8)` and `mod(p, 8)` is `8 ≠ 0`;
* the condition for `1 <= i <= length(d) ? d[i] : 0` is
  `(1 ≤ i ∧ i ≤ length d) → (1 ≤ i ∧ i ≤ length d)`;
* a shift or `2^j` by a variable gets a range condition even under a guard that implies it.

These conditions also spread to every caller. A small spec at the leaves gives the top-level
spec a huge `.ok`, and that is what triggered the timeouts of gap 3. To stay total, the
Inflate spec spells simple operations in contorted forms:

* `inflate_byte(d, i)`, meaning `d[i]` or 0, is a sum over `k in 1:length(d)` with
  `k == i`;
* `inflate_bit_of(x, j)`, meaning bit `j` of `x`, is a chain of constant masks;
* `inflate_table(t, i)` and `inflate_skip(d, q)` use similar sums.

The kernel-checked lemmas `bit_of_eq` and `bit_eq` in `Bits.lean` state what these mean.
But a reviewer still has to read the Julia text, which is trusted.

Suggested fix: in `compiler/src/contract_expr.jl`, drop a definedness condition that is
constant-true or implied by the enclosing guard. The spec could then say
`1 <= i <= length(d) ? d[i] : 0` and `(x >> j) & 0x01`. This changes trusted code, so it
needs a decision from the project owner.

**Status:** Fixed for literals and index guards (`compiler/src/contract_expr.jl`,
`spec.jl`; the display only). A literal divisor, a nonnegative literal exponent and a
literal shift amount in range produce no definedness condition. A guard
`1 <= i <= length(d)`, also split across `&&` or written with `>=`, marks `d[i]` as in
range in the guarded branch, through the same `env.ranges` mechanism that
`for k in 1:length(d)` already used. The trusted syntax is unchanged, and the
kernel-checked `eval_defined`, `evaluation` and `present` lemmas link it to the display,
so a wrong simplification cannot compile. `Claims` of contracts with literal divisors lose
conjuncts such as `16 ≠ 0`; a proof that builds such a witness by hand loses one component
(`test/tactics/ArrayLayout`). A variable shift amount under a guard (`(x >> j) & 0x01`
with `0 <= j < 64`) still carries its range condition. Tests: `literal_parts`,
`guarded_entry`, `guarded_zero` and `half_guarded` in `test/contracts/cases.jl`; they would
also pass if the dropped conditions came back. `>>` on a signed operand still requires
`IntTy.i64.InRange x`.

The Inflate spec now uses these forms: `inflate_byte` and `inflate_table` index under a
guard, and the stored block starts at `8 * fld(p + 10, 8)`. Before the change, VJL verified
a contract stating that the old and the new spec give the same `inflate_result` and
`inflate_valid_size` on every input. It later replaced its own bit readers, `inflate_bit`
and `inflate_bit_of`, the latter halving its argument recursively because a variable shift
amount is not total, by the contract library's `lsb_bits`.

# Inconveniences

These made proofs longer, or forced changes to the Julia code that exist only to give the
proof something to hold. Gaps 17, 18 and 25 to 28 also rejected correct programs or
proofs.

## 10. Measures of nested loops must share a prefix

Entering an inner loop needs the inner measure to be lexicographically below the outer
one, and `Measure.lt` treats a longer list with the same prefix as smaller. The table
builder therefore needs `tb + 1 - l, 3` / `tb + 1 - l, 2, c` /
`tb + 1 - l, 2, c, 1, l - k` / `tb + 1 - l, 2, c, 0, size - j`. README does not explain
this; I found it by reading `Measure.lt`.

**Status:** Fixed in the documentation. README explains how to compose the measures of
nested loops, with the table builder's example. Composing them automatically would need
each loop's parent in the hint and was not done.

## 12. Large functions give large obligation sets

`inflate_block!` (one loop, two inlined literal paths, table and slow-path decode, length and
distance) produces 323 obligations. `vjl_vc` alone takes about 105 s before any automation
runs. Moving the match copy into its own function with a contract helped. Splitting further
means more contracts just to keep the proof tractable.

**Status:** Obligations generate quickly since gap 18; their number and the automation
cost are unchanged. On the same machine and toolchain, the obligations of
`inflate_block!`'s loop (70 goals) are generated in 0.9 s instead of 1.3 s, and the
largest segments, `inflate_tables!` and `inflate_dynamic!`, in 0.6 s instead of 789 s and
65 s. Automation for a goal still costs what it did.

## 17. Code that relies on integer wraparound cannot be verified

Reported independently by a collaborator working on Nemo, which in places exploits
`Int`/`UInt` overflow on purpose (hash mixing, modular tricks).

The trusted model gives `+`, `-` and `*` Julia's wrapping semantics (`Prim.lean`:
`t.wrap (a + b)` and so on). The verification-condition generator is stricter. `Sym.lean`
lowers `.add`, `.sub` and `.mul` through `symArith`, which emits an `overflow` obligation
`t.InRange (a op b)`, and README documents this ("`overflow`: machine arithmetic does not
wrap"). A program whose correctness *depends* on wraparound therefore has an unprovable
obligation, however good the proof. This is sound (it refuses), but it rules out a whole
class of real code. Shifts, bitwise operations and `%` conversions are different: they
are modelled with `wrap` and carry no such obligation. Inflate relies on that, because its
bit buffer discards high bits through `u64` shifts, which needed no special treatment.

Workarounds that stay inside the current tool:

* Widen, compute, then truncate with a conversion, e.g. `((a % UInt128) * b) % UInt64`.
  The 128-bit product of two 64-bit values cannot overflow, and `% UInt64` is a wrapping
  conversion (`wrapTo`) with no obligation. This changes the code and may cost speed.
* Express the wraparound with bit operations where possible: addition modulo `2^k` as a
  masked sum, multiplication by a power of two as a shift.

A proper fix would offer wrapping rules beside `symArith`, for example by recognising
`Base.add_int` on unsigned types in contexts the user marks as intentionally modular, or
a contract-level annotation that selects the wrapping rule for a function. The model
already has the right semantics, so only the symbolic rule and its soundness proof in
`Logic/Sound/Primitives/` would change.

**Status:** Fixed as an opt-in. `vjl_wrapping f` in a proof file makes `+`, `-`, `*`,
negation and `abs` in `f`'s segments, and in code inlined into them, take the model's
wrapping value `t.wrap (a op b)` without an `overflow` obligation. `Claims` and the model
are unchanged; the rule is proved against the same `Prim` execution
(`symWrapArith_sound`). Without the declaration, signed arithmetic keeps its `overflow`
obligations; since 6c584cd, unsigned `+`, `-` and `*` wrap without it, so the description
of `symArith` above now applies to signed types only. Whether verified code
should show its permission to wrap in the Julia source, as an annotation, is a question
for the owner. Tests: `test/rejected/WrappingExact` and
`test/rejected/WrappingCallee`; the FNV step in `test/tactics/Wrapping` is unsigned and
passes without `vjl_wrapping`. A positive signed test and tests for negation and `abs` are
missing.

## 20. Obligation names shift when the code changes

Obligations are numbered by kind in order of appearance: `entry.bounds`,
`entry.bounds.2`, and so on. Adding four `zeros(...)` allocations to `inflate_dynamic!`
added four `bounds` obligations in front, so the proof's old `entry.bounds` case (a real
array access in the middle of the function) now named a trivial allocation check. The proof
failed with unrelated errors ("unknown identifier `b1`") far from the change. The source
line is already in the obligation text (`entry.bounds@L366`). Keying case names by line,
or by line and column, would keep unrelated cases stable when unrelated code moves.

**Status:** Fixed. Every obligation is named after its structural site, and only
obligations with the same site are numbered (`lean/Vjl/Proof/Logic/Tactic.lean`, `split`).
The site of a `pre` or `variant` is the callee and of an `inv` or `measure` the loop, as
before; every other kind names its operation and up to three of the variables it
involves, or its literals when it has none: `f.loop1.bounds.buf[i]`,
`f.entry.overflow.add(i,j)`, `f.entry.convert.u8(x)`, `f.entry.alloc(n)`, `f.entry.div(a,b)`,
and `f.entry.post(status)` or `f.entry.post(bb,ip,cnt,op,-1)` after the returned value
(marked by `Ret` in `postQ`, which reduces to the postcondition). Lines are not part of a
name, so moved lines keep every name, and an added obligation renumbers only obligations
with its own site. A goal's tag keeps the former position-numbered name as a second
component, `«f.entry.overflow.add(i)».«f.entry.overflow.3»`; `case` accepts either, and a
site name can never equal a former name, so proofs written against the former names
still select the same goals. `julia test/case_names.jl X.jl X.lean` records which goal
each `case` selects and rewrites the proof and its local modules to site names; every
proof outside `examples/algorithms/Inflate` now uses them. `test/tactics/Names` checks the site
names and that both names of every goal select it; `test/proof_stability.jl` also
verifies Schreier–Sims with its unchanged proof after inserting an allocation and an
overflow check before the named cases of `sims_table`'s inner loop, which shifted their
former names.

## 21. Status codes need an explicit range in every contract

A helper that returns a status (`0` or `-1`) and a caller that tests `status < 0` leave a
gap: the contract said what happens for `status = 0` and `status ≠ 0`, so the caller had to
consider a positive status that continues with garbage. `inflate_block!` and
`inflate_dynamic!` each needed an added clause `result = 0 ∨ result = -1`. This is not a
soundness problem (the proof just fails), but each such omission surfaces only in the
caller, several hours of obligation generation later. An enum-like return type, or the
tool reporting the range of literal return values, would catch it at the callee.

**Status:** Fixed. `vjl_spec` warns when a helper returns only integer literals that its
postcondition does not mention, and `#vjl_hint f` lists the literal return values. README
advises stating the range of a status. Test: `vague_status` in `test/tactics/Names`.

## 24. The Lean upgrade to v4.36 broke unfolding inside spec conditionals

The proofs were written against Lean v4.32. On v4.36, `simp only` and `dsimp only` rewrite
the condition of an `if` but no longer its `Decidable` instance. Unfolding a spec helper
inside a generated `if` (`simp only [Specs.inflate_kind....value]`) then leaves a term
whose instance still mentions the folded helper. The next `rw [if_pos ...]` reports that
the pattern is missing, and `rw [hs]` reports a motive that is not type correct. Neither
message points at the cause. `rw` also now picks a different `if` first in nested
conditionals.

The fixes keep the goal folded. Each folded helper gets an equation (`have e :
Specs.inflate_cl_next....value d p CL prev = n := by simp only [..., hs]`), `lia` uses it to
discharge the `if_pos`/`if_neg` side goal, and `rw [e]` runs only after the `if` is gone.
Nested conditionals use `split_ifs` and close each branch, unfolding only in the
hypotheses. Generated `value` definitions that took the tested helpers as arguments, or
an `if` lemma in the library that tolerates the instance, would make such proofs immune.

**Status:** Fixed within the tool's reach. `vjl_if h` rewrites the `if` that `h : c` or
`h : ¬c` decides, whatever its `Decidable` instance, and `vjl_spec_cases f` adds
`f.if_pos` and `f.if_neg`, so proofs rewrite with equations instead of unfolding inside an
`if`. Test: `test/tactics/Cond`. The change in Lean v4.36 itself is upstream.

## 27. Large proofs exceed the memory limit on machines with many threads

With the gap 18 fix the Inflate verdict no longer times out, but in the test suite it then
stopped with "Lean stopped with exit status 134". The sandbox limits address space
(`prlimit --as`, 64 GiB by default), and Lean reserves about 1 GiB of stack for every
thread it starts. `vjl-export` elaborates every proof module whose imports are ready in a
thread of its own, next to one worker per hardware thread: 57 threads on a 32-thread
machine, 69 GiB of address space, of which 6–7 GiB were resident. A 40-thread Lean program
that does nothing reserves 54 GiB. The more hardware threads a machine has, the smaller the
proof that hits the limit.

**Status:** Fixed. The sandbox sets `LEAN_STACK_SIZE_KB` from `VJL_STACK` (MiB per thread,
default 256), which the Lean runtime applies to every thread. The same 40 threads then
reserve 17 GiB, and the Inflate verdict runs within the default limits. README lists
`VJL_STACK`.
