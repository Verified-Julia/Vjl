# Reed-Solomon correction over GF(256)

Given a transmitted codeword `x` of length `n` and dimension `k`, each decoder restores `x` from any received word differing in at most `floor((n-k)/2)` byte positions. The contract ranges over all `1 <= k <= n <= 255`. It includes shortened codes, odd redundancy, the zero codeword and the case `n = k`. If every codeword is farther from the received word than this radius, the contract permits any returned word.

```julia
@spec rs_restores(x::Vector{UInt8}, received::Vector{UInt8}, out::Vector{UInt8}, k::Int64) =
    !rs_codeword(x, k) || 2 * rs_distance(x, received) > length(received) - k || out == x

@spec function rs_corrects(received::Vector{UInt8}, k::Int64, out::Vector{UInt8})
    n = length(received)
    return all(u -> rs_restores(rs_word(u, n), received, out, k), big(0):big(256)^n-1)
end
```

`rs_word` reads the low `n` base-256 digits, preserving leading zero bytes in the last positions. The packing theorem gives an index for every typed vector of length `n`. The proof uses that inverse to obtain the ordinary statement quantified over words. Each decoder computes the syndromes directly from the received bytes. [Julia specification](Code.jl) | [Packing and Hamming distance](Words.lean) | [Correction theorem](Correction.lean)

| Julia entry point | Error locator | Error magnitudes |
| --- | --- | --- |
| `rs_pgz` | Peterson-Gorenstein-Zierler, with a descending search through the Hankel systems | Vandermonde system |
| `rs_berlekamp_massey` | Berlekamp-Massey discrepancy updates | Vandermonde system |
| `rs_sugiyama` | Sugiyama's extended Euclidean algorithm | Forney's formula |
| `rs_forney` | Berlekamp-Massey | Forney's formula |

Forney computes the value of an error at a location supplied by the locator. The last two entry points use the same magnitude calculation, with independently constructed locators. If the denominator is zero, the Julia magnitude step keeps the received byte. At every actual error position within the correction radius the proof establishes that the denominator is nonzero. The field inverse uses `a^254`, which returns zero for the zero byte. [Julia pipelines](../ReedSolomon.jl) | [Forney's residue identity](ForneyMath.lean) | [FLINT's Reed-Solomon tutorial](https://flintlib.org/doc/tutorials/algebra/reed-solomon.html)

Bytes represent polynomials in a primitive element `alpha = 0x02`, modulo `x^8 + x^4 + x^3 + x^2 + 1` (`0x11d`). Word positions hold coefficients in increasing degree. A codeword polynomial vanishes at `alpha^1, ..., alpha^(n-k)`. The first `2*floor((n-k)/2)` evaluations of a received polynomial give the syndrome sequence. An error at position `i+1` contributes a factor `1 - alpha^i * z` to the locator. These conventions fix byte order, shortening and the first root for interoperating encoders. [Field representation and generator order](FieldModel.lean) | [Syndrome loop](CodeProof.lean) | [Independent test encoder](../../../test/reed_solomon.jl)

For `e` errors, the PGZ syndrome matrix factors into a matrix of powers of the error positions, an invertible diagonal matrix and the transpose of the first factor. Above dimension `e` it is singular. At dimension `e` it is invertible, because the error positions are distinct and every error magnitude is nonzero. This explains the descending search even when the first syndrome vanishes. The other locators solve the polynomial key equation. Their degree bounds and normalization force the same locator. [PGZ factorization](PGZMath.lean) | [PGZ search](PGZLocator.lean) | [Key equation](KeyEquation.lean)

```sh
bin/vjl verify examples/algorithms/ReedSolomon.jl examples/algorithms/ReedSolomon.lean
julia test/run.jl ReedSolomon
```
