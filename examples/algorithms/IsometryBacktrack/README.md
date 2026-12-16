# Lattice isometry by bounded search

`examples/algorithms/IsometryBacktrack.jl` specifies whether an integer matrix `U` with
`U * GM * transpose(U) == GL` exists by enumerating every matrix in a finite box. The
implementation instead searches rows among short vectors, and the kernel checks it against
the enumeration.

Why the enumeration means the property, for positive definite Gram matrices: a row `u` of
`U` satisfies `u * GM * transpose(u) = GL[i][i]`, and Cauchy-Schwarz in the inner product
of `GM` gives `u[j]^2 <= GL[i][i] * inv(GM)[j,j]`. The specification bounds both diagonal
entries by their traces and computes the integer radius from the determinant and
cofactors. Equal determinants force an integer solution to have determinant `1` or `-1`.
The precondition bounds the dimension by 12 and the number of short vectors by
`3^12 * 2^16`, so coordinates fit the work vector.
