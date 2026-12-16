# Partitions with fixed values and multiplicities

The original is Oscar.jl pull request 6526, head commit `d51b8935e574c2b7cf46918006685f3cab021400`, which replaces the port of algorithm "partb" by a backtracking search over multiplicities.
The source excerpts contain lines 588–895 of `src/Combinatorics/EnumerativeCombinatorics/partitions.jl` and lines 181–220 of `types.jl` at that commit. Oscar.jl is licensed under GPL-3.0-or-later.
[Pull request](https://github.com/oscar-system/Oscar.jl/pull/6526) · [Issue 6498](https://github.com/oscar-system/Oscar.jl/issues/6498) · [Unmodified excerpt](upstream/partitions.jl) · [State type](upstream/types.jl) · [Verified transcription](Algorithm.jl) · [Julia contract](../Partitions.jl) · [Regression tests](../../../test/partitions.jl)

`partitions(n, k, v, mu)` iterates over the partitions of `n` into exactly `k` parts whose values come from the strictly increasing vector `v`, using `v[j]` at most `mu[j]` times.

## Contract

[`Partitions.jl`](../Partitions.jl) is the whole contract. `in_partitions(p, n, k, v, mu)` runs the iteration and returns `true` as soon as the current partition equals `p`, and `false` when the iteration ends. For every admitted input it terminates with

```julia
result == is_partition(p, n, k, v, mu)
```

Read from left to right this says that every vector the iteration produces is a partition of `n` with `k` weakly decreasing parts, each a value of `v`, with `v[j]` occurring at most `mu[j]` times. Read from right to left it says that the iteration produces every such partition. `p` is arbitrary, so no enumeration of candidates appears in the contract.

The precondition is the invariant of `PartitionsFixedNumPartsAndValues` (`n ≥ 0`, `k ≥ 0`, equal lengths, `v` strictly increasing and positive, `mu` positive) and two size conditions.

| Condition | Reason |
| --- | --- |
| `k < MAX_LENGTH`, `length(v) < MAX_LENGTH` | Julia can allocate the work vectors of `k + 1` and `length(v) + 1` elements. |
| `n * length(v) <= typemax(Int64)` | Each value contributes available parts of sum at most `n`, so no prefix sum wraps and no bound is capped. |

Inputs with `n * length(v) > typemax(Int64)` are outside the contract. For them the pull request can compute with wrapped prefix sums and capped bounds (`st.capped`, `_max_sum_capped`). VJL's proof rule for `+` on `Int64` requires the exact sum to fit, so this path is compiled and shown unreachable under the precondition, and its arithmetic is not verified.

The verdict covers `Int64` inputs. The contract does not state the order of the iteration or that no partition is produced twice.

Three library contracts are assumptions about Julia Base: `Base.Checked.add_with_overflow` for `Int64` and `Int128` (the flag is set exactly when the exact sum leaves the type; otherwise the result is the sum) and `searchsortedlast` on a weakly increasing `Vector{Int64}`. VJL has no primitive for `checked_sadd_int` and accepts loop invariants only for functions of the program.

## What is verified

The verdict is about [`Algorithm.jl`](Algorithm.jl), a transcription of the pull request. The search code keeps its statements, order and arithmetic. Three things differ from the excerpt, each forced by what VJL can currently compile or prove:

* **State as arguments.** The fields of the mutable `PartitionsFixedNumPartsAndValuesState` are passed as separate arguments, and `_descend!` and `_next!` return `(found, depth, t, s)` instead of storing `depth`, `t` and `s`. The compiler declines writes to a vector read from a struct field when two input arrays could overlap.
* **Set-up split.** `_initial_state` is split into `_capacities!`, `_capped_level` and `_minsums!`, with the allocations and the early exits in `_in_partitions`. `w` is `v`, as in the excerpt for `T === W`.
* **Iteration.** `iterate` is replaced by the loop of `_in_partitions!`: `_descend!` or `_next!` for the first partition, `_next!` for each further one. It compares the work vector `x` with `p` in `_same`, an explicit loop, as the proof layer has no rule for `==` on vectors. No partition is copied.

`julia test/run.jl Partitions` also runs the unmodified excerpt, the transcription and the contract predicate against each other: on 400 random inputs, for every vector of `k` numbers in `0:n+1`, membership in the excerpt's list, `in_partitions` and `is_partition` agree. That agreement is a test. The kernel-checked statement is about the transcription.

## Proof

`Lst w C l t s` lists the partitions with `t` parts and sum `s` that use the values `w[1:l]`, level `j` at most `C[j+1] - C[j]` times, by choosing the number of copies of `w[l]` from the largest down. [Definitions](Enumeration.lean)

Membership in `Lst v C r k n`, with `r` the number of values at most `n`, is the Julia predicate `is_partition`. [Reference and contract](Reference.lean)

The cuts of the search are statements that a branch of `Lst` is empty: capacity, the upper bound against `MaxS` (the sum of the largest available parts), the lower bound against `minsums`, the levels skipped by the galloping search (L), and the monotonicity of the two bounds in the multiplicity (M1, M2). `MaxS` has the closed form that `_max_sum` computes from the prefix sums. [Pruning](Pruning.lean)

The stack `lev`, `cnt` holds frames `(level, count)`. `Tail` lists what the search still owes: for each frame, top first, the branches with smaller counts. `_descend!` turns `Lst top t s` into its first element and the `Tail` of the frames it pushed, or into that `Tail` alone at a dead end. `_next!` replaces the `Tail` of the stack by the next partition and the `Tail` of the new stack. It terminates because the frames, read as digits in base `k + 1`, decrease. [Specifications](Specs.lean) · [`_descend!`](Descend.lean) · [`_next!`](Next.lean)

The membership loop keeps `Lst` split into the partitions already compared, none equal to `p`, the current one, and the `Tail` of the stack. [Loop](Main.lean)

The tables are related to the available multiplicities `min(mu[j], k, div(n, v[j]))` by `Input`; the precondition's product bound gives the `Int64` range of every product and sum. [Tables](Tables.lean) · [Entry](MainEntry.lean) · [Precondition witnesses and library witnesses](Domain.lean)
