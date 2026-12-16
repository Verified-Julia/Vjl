# Contracts

```julia
function swap!(v::Vector{Int64}, i::Int64, j::Int64)
    @modifies v
    @requires 1 <= i <= length(v) && 1 <= j <= length(v)
    @ensures v[i] == old(v)[j] && v[j] == old(v)[i] &&
             all(k -> k == i || k == j || v[k] == old(v)[k], 1:length(v))
    v[i], v[j] = v[j], v[i]
    return nothing
end
```

| Annotation | Meaning |
| --- | --- |
| `@requires P` | Precondition. |
| `@ensures Q` | Postcondition. `result` is the returned value; `old(x)` is a parameter or global on entry. |
| `@modifies v w` | The named mutable arguments, and storage reached through them, may change. |
| `@invariant I` | Holds whenever control reaches this point, usually the top of a loop body. A name means the variable of that name assigned on every path to this point, a local before a parameter; a name with no such single variable is rejected. |
| `@decreases e` | Decreases on each iteration or recursive call. A tuple compares lexicographically. A recursive call may assume the conditions that guard it: the test of an `if` or `? :`, the left side of `&&`, the negated left side of `||`. |
| `@spec function f ... end` | A function for use in contracts. |
| `@library function f(x::T)::R ... end` | A contract for a function VJL does not compile. |
| `@model T S` | Contracts read values of library type `T` as values of `S`. |
| `@instance f(::T, ...)` | A concrete signature to verify for a generic method. |

`@requires`, `@ensures` and `@modifies` come first in a function body. Only functions with
a contract, a `@requires` or `@ensures`, are verified; others are checked as part of their
callers, and `@modifies` without a contract is rejected. A recursive function needs a
contract. A method with keyword arguments or varargs cannot have one. A contract on a method
with default arguments covers the full signature; the shorter methods Julia generates are
checked in their callers.

## Meaning

Integer arithmetic in contracts is exact, for unsigned types too. `a + b` on `Int64`
arguments wraps in the code but not in the contract, so a function returning `a + b` needs a
precondition that keeps the sum in range. In the code, unsigned `+`, `-` and `*` wrap as in
Julia and need no such precondition: for `UInt64` the code computes `mod(a + b, 2^64)`, and
the contract says which value it expects, as in `@ensures result == mod(a + b, 2^64)`. The
overflow test `a + b < a` is false in a contract; write `a + b > typemax(UInt64)`.

A contract must be defined: no index out of bounds, division by zero, conversion that does
not fit, or negative exponent. Guard with `&&`, as in `1 <= i <= length(v) && v[i] > 0`.
VJL proves that every `@requires` is defined for all arguments of the declared types and
that some argument satisfies it.

Definedness takes types and guards into account. The arguments of a `@spec` function have
their declared types, so in

```julia
@spec byte(d::Vector{UInt8}, i::Int64) = 1 <= i <= length(d) ? Int64(d[i]) + 1 : 0
```

the conversion always fits and `byte` is total. A call whose arguments VJL cannot show to
have those types, from their own types and the guards around the call, keeps the
conditions. A guard bounds what it protects: `0 <= j < 64 ? (x >> j) & 1 : 0`,
`y == 0 ? 0 : div(x, y)`, `1 <= k < n && n <= length(d) ? d[k] : 0`,
`isempty(p) ? 0 : p[end]` and `y < x ? div(1, x - y) : 0` need nothing more. A guard
compares any two integer expressions or tests `x in a:b` or `isempty(v)`, combined with
`&&`, `||` and `!`; the range of `all`, `any`, `sum`, `count` or a comprehension bounds its
variable. VJL reasons about sums and differences of variables, lengths, elements, fields
and calls with constant factors, chains of comparisons (`k < n <= length(d)`) and offsets
(`i + 1 <= length(d)`); `length(v)` is at least 0 and `b^k` for a literal `b ≥ 1` at least 1.
A condition an expression has already required counts too: in `Int64(UInt8(x - lo))` the
outer conversion needs nothing, and a second `v[i]` needs no second bounds check. The
`else` branch of a value `?:` whose test can be undefined does not count on the test's
checks, since it is also the value where the test fails. A bounds check is shown whole or
not at all. A recursive `@spec` function that keeps a definedness condition shows its
conditions without help from guards, so that Lean sees every guard its recursion needs.

A `@spec` function may start with `@requires`, its domain:

```julia
@spec function byte(d::Vector{UInt8}, i::Int64)
    @requires 1 <= i <= length(d)
    Int64(d[i])
end
```

A call is defined exactly when the domain is defined and true at its arguments and the
body is defined there; outside the domain it is undefined, like `d[0]`, and the Julia
function throws an `ArgumentError`. The body needs nothing the domain implies. A call
whose guards or binder imply the domain, as in `all(i -> byte(d, i) < 256, 1:length(d))`,
needs no condition; any other call shows `Specs.byte.ok d i`. Goals show
`Specs.byte d i` as `if 1 ≤ i ∧ i ≤ length d then d⟦i⟧ else default`, and the generated
`Specs.byte.eq (h : 1 ≤ i ∧ i ≤ length d) : Specs.byte d i = d⟦i⟧` (`↔` for a
predicate) is the form a proof needs. A domain may not call its own function, and a
recursive call has to meet the domain like any other call.

A `@spec` function with one method, called at its declared argument types, is `Specs.f`
in Lean. A `Bool` function is the predicate `Specs.f` where a condition calls it and the
`Bool` `Specs.f.value` where a value does. Any other call names the argument types,
`Specs.f.vec_u8__i64`, with a struct written by its label, `Specs.f.Boxed_UInt8`; a label
that two types share gains its module. A version that does not assume the argument types
ends in `.exact`. A name depends only on the method and the argument types; adding a second
method renames the function. `vjl proof` writes `open Specs`, so goals read `byte d i`.

An argument not listed in `@modifies` has the same contents on return. A listed array may
change its elements and size, and may move to new storage when it grows. Another array
that shares its storage, such as `vec(reshape(a, 2, 1))`, sees the writes. Globals are
compared through `old`.

## Expressions

* Integers of every width and `BigInt`: `+ - * % div rem fld mod ^ abs min max big`,
  conversions, `typemin`, `typemax`, comparisons and chains, `iszero`, `iseven`, `isodd`,
  `x in a:b`.
* Fixed-width bit operations: `& | xor ~ << >> >>>`.
* `Bool`: `&& || ! & | xor`, `c ? a : b`, `if ... elseif ... else ... end`.
* Local definitions in a block: `x = e; ...` with a new name.
* `Float64`: rounded `+ - * /`, `sqrt`, `abs`, `Float64(i)`, `isnan`, `isfinite`,
  `isequal`, `decompose`, comparisons.
* Strings: `length`.
* Vectors: `v[i]`, `v[end]`, `v[a:b]`, `length`, `isempty`, `first`, `last`, `sum`, `in`,
  `==`, literals, `[v; w]`, `[e for k in a:b]`.
* Matrices: `m[i, j]`, `size(m, d)`.
* `all`, `any`, `sum` and `count` over a range, `eachindex(v)` or a vector, as
  `count(k -> P, xs)` or `count(P for k in xs)`. An empty `sum` is 0.
* `maximum` and `minimum` of an integer vector, `maximum(k -> f, xs)` and
  `maximum(f for k in xs)`, undefined when empty as in Julia.
* `findfirst(k -> P, xs)` over a range, `eachindex(v)` or a vector, compared with
  `nothing` (`=== nothing`, `!== nothing`, `isnothing`), or as
  `something(findfirst(k -> P, xs), d)` with an `Int64` default, the position of the first
  `k` that meets `P`; the latter needs a `P` defined on all of `xs`.
* Dictionaries with fixed-width integer keys and values: `haskey(d, k)`, `d[k]` (undefined
  when `k` is missing), `get(d, k, x)` with `x` of the value type, `length`, `isempty`.
  Goals show `Vjl.IntDict.has d k`, `Vjl.IntDict.get d k x` and `d.length`. In the
  obligations of a function with a dictionary argument `d`, its entries read
  `IntDict.ofFields d.1`, the rows the symbolic rules track; `vjl_bridge` and
  `vjl_witness` relate them to the contract's `d` themselves.
* Tuples and structs: `t[1]`, `p.x`, `Point(a, b)`, `==`, and vectors in the fields of an
  immutable struct or tuple argument.
* Named tuples: `(lo = a, hi = b)` and `t.lo`. A struct or named tuple can be the result
  of a `@spec` function, and goals read its fields by name: `p.x`, `t.lo`, and `b.value`
  for a `Boxed{Int64}`. Each record type whose fields a contract reads has a reducible
  name, `Specs.Point := Int × Int`, `Specs.Named_lo_hi` or `Specs.Boxed_Int64`, and its
  fields are functions of it, `Specs.Point.x`, which Lean prints with field notation. The
  parameters and results of `@spec` functions and the binders of `f.requires` and
  `f.ensures` have the record type, so a proof about them may write `p.x`. In the
  obligations of the function itself an argument is the tuple the symbolic rules track,
  and a field shows as `Point.x (p.1, p.2.1)` (with `open Specs`); the generated
  `Specs.Point.x_mk` rewrites it to `p.1`.
* With `using VJL.Spec`: `bit(x, j)`, bit `j ≥ 0` of `x` in two's complement;
  `lsb_bits(bytes, p, n)`, the `n` bits of a `Vector{UInt8}` from bit `p` on, least
  significant first, reading zeros outside the vector, defined when `n ≤ 63` as in Julia
  (the value itself has no cap); `msb_bits(bytes, p, n)`, the same with the bits of each
  byte read from the most significant down and the first bit read as the most significant
  of the result; `slice(v, a, b)`, the part of `v[a:b]` inside `v`;
  `bits(x, lo, n)`, the `n` bits of `x` from bit `lo` on, as a nonnegative number, defined
  when `lo ≥ 0` and `0 ≤ n ≤ 63`; `reverse_bits(x, n)`, the low `n` bits of `x` in reverse
  order, defined when `0 ≤ n ≤ 63`; and `popcount(x)`, the number of ones of `x ≥ 0`.
  [Spec.jl](../contracts/src/Spec.jl) defines them in Julia. `issorted(v)` on a
  vector of integers is Julia's.
* Calls to `@spec` functions.

Rejected: generators over several iterators (nest them), functions the program redefines,
names that clash with a local variable, parameter or contract operation, a parameter the
method reassigns (use `old(x)`), macros, and a vector nested three deep
(`Vector{Vector{Vector{Int64}}}`), inside the elements of a vector, inside a mutable struct or
a returned tuple, or in a global. A vector of vectors, and a tuple or immutable struct
argument holding vectors, can be read.

## Real numbers

`VjlReal(x)` is the exact real value of an integer or a finite `Float64`. Arithmetic with a
`VjlReal` operand is real arithmetic, so `VjlReal(x + y)` includes the rounding of the
addition and `VjlReal(x) + y` does not. The real operations are `+ - * /`, `abs`,
nonnegative integer powers, comparisons and `gamma` (Mathlib's `Real.Gamma`). `all` and
`any` also range over `closedinterval(lo, hi)`.

```julia
@requires q > 0 && 0 <= p <= q
@ensures abs(VjlReal(result) / 2^96 - gamma(1 + VjlReal(p) / q)) <= VjlReal(1) / 2^55
```

## Libraries

```julia
@model ZZPolyRingElem Vector{BigInt}

@library function Base.:*(p::ZZPolyRingElem, q::ZZPolyRingElem)::ZZPolyRingElem
    @ensures result == trim(polymul(p, q))
end
```

A library contract is an assumption; nothing checks it. It also assumes that the function
leaves the program's globals unchanged. VJL proves that it is satisfiable on every input its
precondition admits, and rejects a library contract on a method that has its own contract,
or whose result type is not one Julia infers for the call. Calls to a library function with
equal arguments and equal state are assumed to return equal results. Mark a function that
reads a clock, a random generator or other outside state `@impure` to drop that assumption:

```julia
@library function Base.time_ns()::UInt64
    @impure
end
```

In Lean, a library contract is named after its method: `lib_` and the function, qualified
by its module unless it belongs to Base, Core or the program, then its argument types, each
after `__`, and its keyword arguments as `__kw_name_type`. The contract of `cmp(::ZZRingElem,
::Int64)` is `lib_cmp__ZZRingElem__i64`, with `lib_cmp__ZZRingElem__i64.spec` and the goal
`lib_cmp__ZZRingElem__i64.Realizable`; the result of a call to it is the hypothesis
`lib_cmp__ZZRingElem__i64_post`. Operators are spelled out (`lib_op_add__ZZRingElem__i64`),
and two contracts whose names would coincide qualify their argument types by module as well.
The name depends only on the contract, so it is the same in a script and in a package and
does not change when other code does.

A library that compares objects by identity needs the identity in the model.
`examples/contracts/Hecke/FqPoly.jl` reads a Nemo polynomial over a prime field as
`[p, field, ring, c0, c1, ...]`: the characteristic, the identities of its field and its
polynomial ring, and the coefficients in `0:p-1` without trailing zeros. Its contracts
require this form of every operand and equal headers, because Nemo raises an error for operands with different parents.
`polynomial_ring(field; cached = false)` returns a new ring on each call, so it is
`@impure`. A vector result has a length that fits `Int64`, so a contract whose result can
grow bounds it in the precondition, as `^` does.

`examples/contracts/Hecke/FqResidue.jl` continues with residues of such polynomials. A residue is
`[p, field, ring, n, h0, ..., c0, ...]`: the header of its polynomial ring, the number `n`
of coefficients of the monic modulus, these coefficients, and those of the reduced
representative. Nemo caches a residue ring by its base ring and monic modulus and accepts
operands of distinct ring objects with equal moduli, so the model needs no identity for
the residue ring. A contract can read a vector but not a vector inside a tuple, which is
why modulus and representative share one list.

`examples/contracts/Hecke/EllipticCurve.jl` reads a curve `y^2 = x^3 + a*x + b` over a prime field as
`(p, field, a, b)` and states Hecke's division polynomials by their recurrence. Its contract
is on `Hecke.divpol_g_short`, whose result has one concrete type. The result type Julia infers
for `division_polynomial_univariate` contains a `Union`, which the compiler does not read.

## Generic methods

Keep a method's own signature and list the concrete calls to verify:

```julia
function wordlimit(x::T) where {T <: Unsigned}
    @ensures result == typemax(T)
    return typemax(T)
end

@instance wordlimit(::UInt16)
@instance wordlimit(::UInt64)
```

## How contracts are evaluated

A contract means `Expr.denote` of its tree in
[Contract.lean](../lean/Vjl/Model/Contract.lean). That function is strict: it computes a value
even where it is undefined, so running it would never finish on `all(k -> k < 3,
1:typemax(Int64))`. `Expr.run` in [ContractRun.lean](../lean/Vjl/Proof/ContractRun.lean)
evaluates in Julia's order instead (arguments left to right up to the first undefined one,
a condition before the value it guards, one branch of `?:`, `&&` and `||`, `all` and `any`
up to the first deciding element), and the kernel proves `Expr.Agree.run_eq`: it equals the
meaning wherever each call's runner agrees with its method. Every `@spec` function gets a
runner `Specs.f.run` and the theorem `Specs.f.run_eq`, which the tactic `vjl_runs` proves.
`test/contracts.jl` evaluates each contract with `Expr.run`, proves in the same file that
the trees agree, and compares the results with Julia, including a batch that must finish
within ten seconds.
