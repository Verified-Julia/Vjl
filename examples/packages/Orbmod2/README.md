# Hecke's orbits on binary row vectors

This is a Julia package that depends on `NemoContracts`. `src/Algorithm.jl` holds the annotated
implementation, `src/specs.jl` the contract's `@spec` functions, and `vjl/Algorithm.lean` with the
modules beside it the proof, in the namespace `Orbmod2.Algorithm`.

```sh
julia --project=examples/packages/Orbmod2 -e 'using Pkg; Pkg.instantiate()'
vjl verify --package examples/packages/Orbmod2
```

The original is Hecke 0.41.0, commit `221d6cb4b09b4a09ec470704a9d5ad808402991f`.
The source excerpt contains lines 1-49, 86-122 and 129-191 of `src/QuadForm/OrbitsMod2.jl`, including the upstream license.
The SHA-256 of the entire upstream file is `cbf3adb685c24579af18ae9c406fa4f04336d1301bf4525f6910c3c7e250d180`.
The fidelity test checks the excerpt digest and compares Julia syntax after removing VJL annotations and applying the documented edits. [Original file](https://github.com/thofma/Hecke.jl/blob/221d6cb4b09b4a09ec470704a9d5ad808402991f/src/QuadForm/OrbitsMod2.jl#L12-L191) | [Unmodified excerpt](upstream/OrbitsMod2.jl) | [Annotated implementation](src/Algorithm.jl) | [Regression tests](../../../test/orbmod2.jl)

For square integer matrices invertible modulo two, each generator permutes the `2^n` binary row vectors.
Two vectors are in the same orbit when one reaches the other by right multiplication by a word in the generators, including the empty word.
A shortest such path visits each vertex at most once, so it has at most `2^n - 1` edges.
The postcondition requires every orbit's cardinality and least packed representative, increasing representative order, and coverage of every binary vector.
Bit zero is the first coordinate in the row vector. [Julia contract](src/specs.jl) | [Finite path bound](vjl/Paths.lean)

## Local fixes

The three fixes are available together as a patch against Hecke commit
`221d6cb4b09b4a09ec470704a9d5ad808402991f`. It applies to the complete
upstream file and contains only ordinary Julia and its docstring.
[Download the Hecke patch](upstream/OrbitsMod2.patch)

* **Singular generators.** For the one-dimensional zero matrix the original returns `[(1,0), (1,1)]`. The forward orbit of `1` contains both `1` and `0`. These forward orbits overlap. The original docstring accepts arbitrary square matrices. The local docstring requires invertibility modulo two. The traversal now raises `ArgumentError("generator is singular modulo 2")` when an edge from a nonzero vector reaches zero. The initial zero vector is recorded separately and never enters the worklist. Every nonzero vector is processed against every generator before a successful return. A square linear map is singular precisely when its kernel contains a nonzero vector. Invertible generators therefore follow the original traversal and produce the same pairs. [Original traversal](https://github.com/thofma/Hecke.jl/blob/221d6cb4b09b4a09ec470704a9d5ad808402991f/src/QuadForm/OrbitsMod2.jl#L157-L189)
* **Bitset allocation.** On 64-bit Julia and `T = UInt128`, dimension 70 makes the original signed chunk count negative. Dimension 71 makes it zero, so storing the initial mark raises a `BoundsError` on an empty vector. For `n >= 7` the bitset needs `2^(n-7)` words of 16 bytes each. Starting at `n = 66` its byte count exceeds `typemax(Int64)`. The local code computes the chunk count in `UInt128`, checks it against `div(typemax(Int), sizeof(T))`, and converts it to `Int` only after that check. The original dimension check gives `n <= 127` for Julia's fixed-width unsigned types. Physical memory can run out at much smaller dimensions. [Original allocation](https://github.com/thofma/Hecke.jl/blob/221d6cb4b09b4a09ec470704a9d5ad808402991f/src/QuadForm/OrbitsMod2.jl#L148-L161)
* **Representative reconstruction.** The original shifts the signed chunk index before converting to the packed word type. For one-based chunk `2^56+1` and shift 7, the mathematical base representative is `2^63`, but signed `Int64` produces `-2^63`. This affects `UInt128` at dimensions 64 and 65 even when the bitset byte count fits. The local code converts the nonnegative chunk index to `T` before shifting. The regression exercises this arithmetic boundary without allocating an exabyte-scale vector. [Original scan](https://github.com/thofma/Hecke.jl/blob/221d6cb4b09b4a09ec470704a9d5ad808402991f/src/QuadForm/OrbitsMod2.jl#L98-L109)

## Contract scope

The concrete entry takes `Type{UInt64}` and `Vector{Nemo.ZZMatrix}` on 64-bit Julia.
The generator list is nonempty. Its matrices must have the same dimension, between 0 and 63, and act injectively on binary row vectors.
The loop indices must fit signed machine integers. The packed columns, the worklist, and the result must also fit Julia 1.13.4's backing arrays on a 64-bit platform. The following limits count elements.

| Array | Element size | Maximum admitted count |
| --- | ---: | ---: |
| Packed columns, allocated once | 8 bytes | `2^60 - 1` |
| Worklist, grown by `push!` | 8 bytes | `1,058,375,744,679,798,471` |
| Orbit pairs, grown by `push!` | 16 bytes | `545,222,025,168,310,964` |

Julia checks that the requested byte count is strictly below `typemax(Int64) - 1` before allocating the backing storage. When a full worklist or result vector grows from capacity `c`, Julia chooses the larger of `c+1` and `c + 3*2^floor(7b/8) + floor(c/8)`, where `b` is the bit length of `c` and `b = 0` for an empty vector. Starting from zero, the last accepted capacities for these 8-byte and 16-byte vectors occur at growth steps 151 and 146 respectively. Further growth would raise `ArgumentError` before requesting memory. The source regression and the Lean proof evaluate this recurrence on integers. Sufficient physical memory for the admitted allocations remains an environmental condition. [Julia allocation check](https://github.com/JuliaLang/julia/blob/v1.13.4/src/genericmemory.c#L56-L69) | [Growth formula](https://github.com/JuliaLang/julia/blob/v1.13.4/base/array.jl#L1085-L1101) | [Vector growth](https://github.com/JuliaLang/julia/blob/v1.13.4/base/array.jl#L1158-L1209) | [Capacity certificates](vjl/Storage.lean) | [VJL memory model](../../../TRUST.md#assumptions-about-the-run)

The result needs one pair per orbit. The contract counts orbit minima when the full vector space exceeds the output capacity. For example, the dimension-59 identity action would require `2^59` singleton pairs, which exceeds the limit. The stack holds distinct members of the active orbit, so an upper bound on each orbit's size suffices for its storage. With one generator, popping one vertex discovers at most one new vertex and the stack always holds at most one word. Thus a single generator cycling all `2^63-1` nonzero vectors has two output pairs and meets both growth bounds. The input predicate first compares the full space size against each capacity, which immediately discharges these bounds in small dimensions. [Julia contract](src/specs.jl) | [Worklist bound](vjl/Visit.lean) | [Storage equivalences and the single-cycle case](vjl/StorageBridge.lean)

The four library contracts, from `NemoContracts`, describe Nemo's integer-matrix dimensions, entry access, and integer parity. The `@model` encodes a matrix as its row count, column count and row-major entries. For example, `[2, 3, 10, 20, 30, 40, 50, 60]` describes a 2-by-3 matrix whose entry at `(2, 1)` is 40. Keeping both dimensions distinguishes `0 x 3` from `3 x 0`. The Julia predicate checks `length(g) >= 2` first so its reads of `g[1]` and `g[2]` are defined even when testing an arbitrary list. It then requires exactly one entry per matrix position. The Lean adapter derives its bounds from that predicate. Its index notation is one-based, as in Julia. [Julia model and predicate](../../contracts/Nemo/ZZMatrix.jl) | [Parity](../../contracts/Nemo/ZZRingElem.jl) | [Adapter proofs](vjl/Library.lean)

In Nemo 0.57.1 the dimension methods return the header fields. The entry accessor reads a row and column using the matrix's stride and copies the integer. Nemo tests oddness on the integer reduced to a machine word, which preserves parity for signed inputs. [Nemo dimensions](https://github.com/Nemocas/Nemo.jl/blob/f348d67469a3e481ef0a321774473f52fd70e41b/src/matrix.jl#L11-L17) | [Entry accessor](https://github.com/Nemocas/Nemo.jl/blob/f348d67469a3e481ef0a321774473f52fd70e41b/src/flint/fmpz_mat.jl#L52-L60) | [Row and column addressing](https://github.com/Nemocas/Nemo.jl/blob/f348d67469a3e481ef0a321774473f52fd70e41b/src/matrix.jl#L29-L35) | [Integer parity](https://github.com/Nemocas/Nemo.jl/blob/f348d67469a3e481ef0a321774473f52fd70e41b/src/flint/fmpz.jl#L334-L335)

## Proof

The packed product computes each output coordinate as the parity of the dot product between the input row and one matrix column. Packing the columns, masking them with the current vector, and counting the set bits therefore computes the specified right action, including for negative integer entries. [Column parity](vjl/Packing.lean) | [Packed product](vjl/Product.lean) | [Julia row formula](vjl/MatrixBridge.lean)

The worklist invariant states that the discovered set contains the seed, every discovered vertex is reachable from it, and every examined outgoing edge stays in the set. Once the worklist empties, the set is closed under all generators and equals the orbit. A newly marked bit adds exactly its vertex to this set and to the stack. The quantity `2*(total - seen_cnt) + length(todo)` falls whenever a vertex is popped or first discovered. Within a vertex's scan the number of remaining generators also falls. [Traversal theorems](vjl/Traversal.lean) | [Worklist update](vjl/Visit.lean) | [Julia loop invariants](vjl/Invariants.lean)

Finite injectivity makes the completed orbits disjoint. Choosing the first clear bit gives the least representative of the next orbit. Recording the cardinality at completion and exhausting the bitset gives the ordered partition required by the Julia contract. [Bounded paths](vjl/Reachability.lean) | [Julia postcondition](vjl/Partition.lean)

`julia test/run.jl Orbmod2` checks that the public verifier rejects a temporary mutation that records every orbit length as one. For the upper triangular binary shear with rows `(1,1)` and `(0,1)`, the right action interchanges packed vectors 1 and 3. The correct output is `[(1,0), (2,1), (1,2)]`. The mutation reports size one for the orbit represented by 1. [Regression](../../../test/orbmod2.jl)
