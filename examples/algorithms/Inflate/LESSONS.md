# What verifying Inflate taught about VJL, and a plan for big proofs

Inflate is the largest program verified with VJL so far: a complete raw-deflate decoder that
runs at about 95% of libdeflate's speed, proved equal to a reference semantics of the format
on every input. This note gathers what the effort showed about using VJL at that scale. The
evidence is the 29 gaps recorded in `VJL-GAPS.md` (audited on 11 December 2026; the gaps
closed completely are in its history), the measurements below, and the experiments
described with them. The plan at the end orders the changes by expected payoff.

## The proof in numbers

Non-blank lines. The lessons below were drawn from the proof of 11 December 2026 (commit
6020712), and the measures in the proposals refer to it. Since then the proofs use
hypothesis and site names, the spec uses named tuples and `lsb_bits`, and the proofs have
been golfed. Both columns are counted the same way, so a few figures differ slightly from
those quoted in the proposals.

| Part | Lessons | Now |
| --- | ---: | ---: |
| Decoder, `Decoder.jl` | 739 | 739 |
| Spec functions, `Spec.jl` (trusted) | 185 | 159 |
| Lean, in 47 modules | 13,134 | 8,768 |
| obligation proofs (`*P.lean` and the other proof modules) | 7,919 | 4,061 |
| reference model of the format and its laws (`Bits`, `Huffman`, `Tables`, `Copy`, `Semantics`, `ClSem`, `DynSem`, `Main`, `Stored`, `Top`) | 2,788 | 2,393 |
| decoder-level invariants and lemmas (`Steps`, `DynSteps`, `ClSteps`, `Accel`, `FastSem`) | 2,034 | 1,921 |
| helper contracts and loop invariants, `Program.lean` | 393 | 393 |

That is about 12 lines of Lean per line of Julia, down from 18. Inflate's proof is about
twice as large as IsometryBacktrack's, the next largest. The trusted part a reviewer must
read stays small: `Spec.jl` and a three-line contract on `inflate!`. The verdict takes
about three minutes on 8 cores.

What the obligation proofs consist of, then and now:

* **Restated hypotheses:** lines that fetch a hypothesis with `with_reducible assumption`
  by repeating its statement: 1,679 then, 262 now. `DynP.lean` had 642 of them in 2,478
  lines, and the same preconditions were fetched again and again: `0 ≤ nin` 79 times,
  `56 ≤ c1` 71, `nin ≤ buf.length` 50. Those now use the hypotheses' names. Most of the
  262 left fetch facts that have no name, such as branch conditions: `r1.2 ≠ 0` 13 times,
  `i < m` 9.
* **Casts:** 3,443 `.toNat` then, 1,795 now. `DynP.lean` had 1,115; `FastSem.lean` now
  has the most, 432.
* **Machine-to-arithmetic rewrites:** uses of `u8_wrap_of`, `shl_i64`, `and_low_i64`,
  `ashr_i64`, `lshr_u64` and `u32_ops`, each with range side conditions: 72 then, 66 now.
* **Goals proved by hand: 394 then, 314 now.** By kind:

  | Kind | Then | Now |
  | --- | ---: | ---: |
  | invariant preservation | 132 | 117 |
  | postconditions | 116 | 106 |
  | overflow and conversions | 65 | 37 |
  | call preconditions | 45 | 40 |
  | measures | 15 | 6 |
  | other | 21 | 8 |

  The table builders lead: `inflate_littab!` with 53 then and 41 now, `inflate_table!`
  with 47 and 34.
* **Automation dropped or extended:** 14 obligation proofs started from `vjl_vc` without
  automation then. Now 11 of them start from `vjl_auto2 keep`; on the other 3 the closer
  exhausts the recursion depth or the heartbeats. 48 proofs raised the heartbeat limit
  then, up to 16,000,000; 11 now, up to 800,000.

## Lessons

### 1. Fixes to VJL did not reach the proof that found the gaps

Thirteen gaps were fixed in ways meant to shrink proofs like this one:

* named hypotheses (11);
* loop frames (8, 14, 29);
* entry values (7, 19);
* named tuple results (13);
* shared preambles (22);
* `distinct` (18);
* site-named cases (20).

The Inflate proof still carries the old workarounds, because rewriting it to use the fixes
is a migration, not a cleanup. On 11 December, three changes were tried together:
* naming the tuple results of 16 helper contracts with `returns`;
* replacing their `apart` pair lists by `distinct`;
* switching `inflate_fval`'s proof from `vjl_vc` to `vjl_auto2`.

Together they produced 1,902 errors in nine modules, for three reasons:
* The proofs refer to values by identifiers VJL generated: `b1`, `i1`, `c1`, `res` and
  their numbered variants, about 1,800 references in all.
* They build obligations with anonymous constructors, whose components shift when an alias
  pair is added.
* They expect the goal shapes `vjl_vc` produces.

The changes were reverted. One change did go through. Since gap 29, frames keep the facts
about a returned tuple, so `LtFill` no longer needs to restate seven of them. Dropping them
took three edits in `LittabP.lean`.

`test/case_names.jl` migrates case names; nothing migrates the rest. The audit found the
same drift in the documentation: six of the 29 status paragraphs claimed more than the code
does.

### 2. Most of the proof is plumbing, repeated

The numbers above show it: restated hypotheses, casts, bit-level rewrites and hand-proved
overflow goals. The algorithmic content is the reference model, the invariants and some
lemmas, roughly a third of the Lean. The rest connects them to machine values.

Inflate's share of glue is large because almost all of it is machine-level code: a 64-bit bit buffer, packed table entries
and word copies.

### 3. Scale finds its own bugs, and they fail far from their cause

Gaps 15, 18, 22, 25, 27 and 28 appeared only because the program was large:

| Gap | What made it appear |
| --- | --- |
| 18 | 15 array arguments: generating one function's obligations took 789 s |
| 28 | the eleventh integer atom of an `lia` call: the kernel rejected the proof |
| 25 | a large literal next to other integer facts: the stack overflowed |
| 15 | 40–60 hypotheses: `lia` failed |
| 27 | 57 threads: the address-space limit was exceeded |

Each failed with a message that named a theorem, a process or a resource: deep recursion,
exit status 134, maximum heartbeats. None named the goal or the cause. Diagnosing each took
hours of bisection by hand. Until Inflate, the suite had no program of this size.

### 4. The code was shaped for the prover

* Shift amounts are unsigned (gap 6). Since the fix a signed literal amount no longer
  splits paths, but it adds an `overflow` goal and reaches the goals as `IntTy.u64.wrap 8`
  instead of `8`. Written `x >> 8`, the seven shifts of `inflate_store!` broke 14 side
  conditions of its proof, so the amounts stay unsigned.
* Input and output share one buffer (1).
* Parameters are copied into locals (7), and the copies are still in `Decoder.jl`. Since the
  fix they can go: a loop names the entry value of a parameter `x` and its current value
  `x_2`, and a trial without the copies changed the proofs of the eight functions only in
  names.
* Each Huffman alphabet has its own builder call, so that values keep usable names (16).
* Scratch arrays are allocated in callees (18).
* The fused-table builder is split into `inflate_fconst` and `inflate_fval`, with contracts
  of their own, to avoid the kernel failure (28). The split stays after the fix: inlined,
  their branches split the fill loop into four paths instead of two. In a trial on a
  version of the builder fixed to the literal table's width, `vjl_auto2` then left 74 goals
  of `inflate_littab!` instead of 51, all in the builder's large context.
* Six functions of the fast and careful paths take the header position `hdr`, which only
  their contracts read (9). As a ghost parameter it would leave the code, but an invariant
  that mentions a ghost must hold for every value the precondition allows, so every goal of
  the three loops that carry `hdr` would start by instantiating it.
* The spec functions are total: they index under guards, and `lsb_bits` reads a width that
  comes from a table through `min` with the table's maximum (5).

None of this is wrong, but each item makes the verified program differ from the one a
person would write. Some of it costs speed. Allocating the scratch arrays once per stream
instead of in every block would be 0.4% faster, but it would add eleven arrays to three
contracts.

### 5. Specs repeat themselves

`Program.lean` repeats itself in several ways:
* 185 positional projections such as `result.2.2.2.2.1`;
* pairwise `apart` lists with 318 identifiers, including every pair among seven arrays in
  `inflate_litcode!`;
* the same 120-character model call seven times in `inflate_stored!`'s postcondition;
* `8 * (ip0 - 1) - cnt0` and `buf.take nin.toNat` on almost every line.

The invariants of nested loops restate the enclosing one: `TabZero` to `TabFill`, and five
`Lt…` structures that each add the same two fields to their `Tab…` counterpart. Specs are
only 3% of the Lean, but they set the vocabulary of every goal, so their repetition reappears
in the proofs.

### 6. A large proof is slow to iterate on

Every check elaborates all 47 modules, whichever one changed: about three minutes on
32 threads. `vjl gen` writes the generated module, but no target builds a single proof
module against cached builds of the others. A broken change reports everything at once: the
run in lesson 1 printed 1,902 errors and 865 deprecation warnings. In practice, changes were
made in batches and checked blind.

### 7. Automation is all or nothing per function

For each function, either `vjl_auto2` handles it and the author proves what is left, or it
misbehaves (gap 28, budget blowups). Then the author drops to `vjl_vc` and proves every goal
by hand, as in 13 modules here. The goals `vjl_auto2` leaves open have different hypotheses
from `vjl_vc`'s, so a manual proof written for one does not carry over to the other. That is
why the `inflate_fval` switch in lesson 1 failed.

### 8. What worked

* **The engine.** Generating obligations takes a fraction of a second per function since
  gap 18. `seg` and `SVC.sound` needed no change for Inflate.
* **Kernel replay.** The audit re-ran every fix and its tests, with and without the fix. It
  found nothing that could produce a wrong verdict. Every fix outside the compiler produces
  terms the kernel checks.
* **Helper contracts as boundaries.** The copy, the bit refill, the length/distance decode
  and the table builders are proved once. The hot loop uses them through their contracts,
  which keeps `RunP.lean`, the proof of the fastest loop, at 412 lines.
* **Invariants as Lean structures** with named fields, and one reference semantics that
  every proof refers to.
* **Differential fuzzing before proving.** Every variant was fuzzed against zlib and
  libdeflate before any proof work.
* **A gap file** with a test for each fix and an audit of its claims.

## Plan

Stages are ordered by expected payoff for the next large proof. Each item names how to
measure it on Inflate, which serves as the benchmark. The plan is kept as written on
11 December 2026. Several items exist since: site names for goals and hypotheses (1),
`vjl check --module` (3), the first error of each goal with deprecation warnings hidden
(4), `vjl_bits` (11), `Tabulate` (13), `vjl_auto2 keep` (14) and `test/scale` (16).

### Stage 1: make proofs cheap to change

1. **Stable, semantic names.**
   * Name a call's results after the caller's variables: `x, islen, cf = f(...)` gives
     `x`, `islen` and `cf`, never `b1`, `i1` or `res`.
   * Name each alias fact after its pair, e.g. `buf_fast_apart`.
   * Give every conjunction of obligations named fields.

   With these, adding `returns` or `distinct`, or adding an array argument, changes no proof
   text. *Measure:* repeat the changes from lesson 1 and count errors; today there are
   1,902.
2. **`vjl migrate`.** Grow `test/case_names.jl` into a tool that rewrites a proof against
   the current names:
   * replace each `have h : T := by with_reducible assumption` by the named hypothesis that
     states `T`;
   * rename uses of `res.k` and of numbered values;
   * switch case names to site names.

   *Measure:* lines of Inflate before and after. Most of the 1,743 restated hypotheses
   should go.
3. **Check one module at a time.** `vjl check X.jl X.lean --module M` would elaborate `M`
   against cached builds of the generated module and of `M`'s imports. *Measure:* time from
   an edit in `LittabP.lean` to its first message; today about three minutes.
4. **Errors that point at the cause.**
   * Report the first error of each goal, then a summary by module and kind.
   * Keep deprecation warnings out of the verdict's output.
   * Check each obligation's proof term on its own before assembling the theorem, so a
     kernel failure names its goal. Gap 28 needed that done by hand.
5. **Fix `test/snapshot.jl`.** The audit found that it crashes at
   `test/rejected/StructDispatch.jl` with a `BoundsError` in `candidates`
   (`compiler/src/primitives.jl:527`). Until then, the refactor check AGENTS.md requires
   cannot complete.

### Stage 2: smaller specs

6. **Abbreviations in specs.** Either `vjl_spec … where s := …`, or documented reducible
   `abbrev`s that the automation sees through. Apply it to `inflate_stored!` and to the bit
   position `8 * (ip - 1) - cnt`.
7. **Array groups.** Declare once that a set of arrays is pairwise distinct
   (`vjl_arrays tables := littab distab …`), then name the group in `modifies` and
   `distinct`.
8. **Invariants by extension.**
   `vjl_loop f.loop5 extends f.loop4 invariant …` would add fields to the enclosing loop's
   invariant, instead of a new structure that embeds it. This replaces the five `Tab…` and
   five `Lt…` structures with one chain.
9. **Result names by default.** When a Julia function returns a tuple of variables, use
   their names for the results without a `returns` clause.

### Stage 3: smaller proofs

10. **Use the frames.** Once items 1 and 2 exist, drop the facts Inflate's invariants
    restate, such as `BlockLoop.lim_eq` (gap 14). *Measure:* invariant fields and lines.
11. **Bit-level normal forms in the closer.** A simp set that the closer applies under
    range facts would turn machine operations into arithmetic. Today these are the 118
    explicit rewrites, each with side conditions.

    | Machine form | Arithmetic form |
    | --- | --- |
    | `(i >> x) & 255` | `i / 2 ^ x % 256` |
    | `x & (2 ^ k - 1)` | `x % 2 ^ k` |
    | `1 << k` | `2 ^ k` |
    | byte loads | `streamBits` |

    Goals that stay at bit level should go to `bv_decide`, which is in Lean core and leaves
    a certificate the kernel checks.
12. **Invariants over `Int` ranges instead of casts.** Inflate's casts sit mostly in
    quantified table invariants (`∀ t : Nat, (t : Int) < 2048 → …`) and in `2 ^ l.toNat`.
    Index laws alone remove few casts. Stating such invariants
    over `Int` with a range (`∀ t, 0 ≤ t → t < 2048 → …`), and giving the library laws in
    that form, should remove more. *Measure:* `.toNat` in `DynP.lean`, today 1,115.
13. **Arrays as functions.** A library theory for "the array equals `f` on a range". It
    would cover updates by single writes, fills and strided fills, which the table builders
    prove ad hoc (`fill_iff`, `mirror_writeD`, `idx_iset`).
14. **Automation that degrades gracefully.** `vjl_auto2` should leave a goal it cannot close
    exactly as `vjl_vc` produced it. Then a manual proof keeps working when the proof
    switches to automation, and the choice becomes per goal instead of per function.
15. **Call preconditions from the caller's invariant.** The 45 hand-proved `pre` goals
    mostly follow from invariant fields and earlier postconditions. The closer could try
    those first.

### Stage 4: scale and proving power

16. **Large programs in the suite, with recorded times.** Inflate's verdict is already in
    the suite. Add synthetic stress tests for each dimension that broke here:
    * 20 array arguments;
    * 40 integer atoms in one goal;
    * large literals among other facts;
    * a thousand obligations in one function.

    Record their times in `test/perf.tsv`, so that a scale regression fails CI instead of
    surfacing in the next large proof.
17. **Intended wraparound in the Julia source.** Gap 17 left this decision to the owner.
    Unsigned arithmetic now wraps by default, so what remains is signed code.
18. **Lean model functions in contracts.** A contract could call a Lean model function
    directly, with the same trust as a spec function's display. Specs would then no longer
    have to be contorted total Julia (gap 5's sums and masks), and proofs would not need a
    second, hand-written model of the same thing. Inflate's 2,400-line reference model
    partly exists because the generated spec functions are awkward to reason about.

### Expected effect

| Item | Effort | Expected effect on Inflate | Evidence |
| --- | --- | --- | --- |
| 1, 2 | medium | most of 1,743 restated hypotheses; spec cleanups become possible | lesson 1 |
| 3 | medium | about three minutes per edit down to the time of one module | lesson 6 |
| 4 | small | failures name their goal | gaps 25, 27, 28 |
| 5 | small | refactor check runs again | audit |
| 6–9 | small to medium | `Program.lean` and invariant structures shrink; projections and pair lists go | lesson 5 |
| 10 | small, after 1 and 2 | invariant fields removed | gap 14 |
| 11 | medium | 118 explicit bit-level rewrites | lesson 2 |
| 12, 13 | medium | most of the 3,444 casts; the table-builder proofs | lesson 2 |
| 14, 15 | medium | fewer of the 394 hand-proved goals | lesson 7 |
| 16 | small | scale bugs found by CI | lesson 3 |
| 17, 18 | owner decisions | simpler trusted specs | lesson 4 |

Start with items 1–4. They make every later change to a large proof cheaper, including the
rewrite of Inflate that would measure items 6–15.
