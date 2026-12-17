# Examples

`examples/` holds verified programs in three groups. `basics/` shows the language, one
feature per program (`Find`, `Swap`, `SumTo`, `Fact`, `Exceptions`, `Dictionary`,
`MatrixStorage`, ...). `algorithms/` verifies real algorithms, and `Nemo/` verifies functions
of the Nemo library. `contracts/` holds the library contracts for Nemo and Hecke that
several examples include; their Lean laws are in `proofs/Nemo`. The examples in
`algorithms/` and `Nemo/`:

| Example | Verifies |
| --- | --- |
| `Gamma64` | Gamma for every `Float64`: relative error 2^-52 plus 2^-1075 absolute, and IEEE special values |
| `SpougeGamma` | Gamma(n/2) by Spouge's formula with explicit error bounds |
| `SchreierSims` | Group membership and group order by the Schreier-Sims algorithm |
| `ReedSolomon` | Four Reed-Solomon decoders over GF(256) |
| `FrequencyNormalisation` | Likelihood-optimal integer frequency allocation |
| `IsometryBacktrack` | Lattice isometry search against an exhaustive specification |
| `Convolution` | Nemo's polynomial convolution, using library contracts |
| `Schoof` | Schoof's point count of an elliptic curve over a prime field, proved equal to the number of points, with the Nemo and Hecke contracts in `examples/contracts/` and the mathematics in `proofs/NumberTheory` |
| `packages/Orbmod2` | Hecke's orbits of integer matrices on binary vectors, as a package relying on `NemoContracts` |
| `Cmpabs` | Nemo's comparison of absolute values of machine integers, for arguments other than `typemin(Int)` |
| `RoundQuotient` | Nemo's `round(ZZRingElem, a, b)`: the integer nearest to `a/b`, ties away from zero |
| `FpFieldArithmetic` | Negation and equality in Nemo's word-sized prime fields |
| `UnitInverse` | Nemo's `inv` on the integer units, with the realisability proofs of the `cmp` contracts |
| `ZZModRingArithmetic` | Negation, addition, subtraction and equality in Nemo's residue rings of the integers |
| `IntegerFits`, `ExactQuotient` | Nemo's range test for Julia integers and its checked exact division of integers |
| `ScalarMatrix` | Nemo's comparison of an integer matrix with a scalar multiple of the identity |
| `Partitions` | Oscar's backtracking iterator over partitions with fixed values and multiplicities |

```sh
vjl verify examples/algorithms/Gamma64.jl examples/algorithms/Gamma64.lean
```
