<p align="center"><img src="https://github.com/Verified-Julia/Vjl-Media/blob/main/vjl-logo/vjl-logo.png" alt="VJL" width="240"></p>

# VJL

VJL proves that Julia functions meet their contracts. It translates a function, as Julia
has typed it, into a program for an interpreter written in Lean, and accepts a proof that
the program meets its contract only if the Lean kernel checks it.

```julia
function find(v::Vector{Int64}, x::Int64)
    @ensures (result == 0 && !any(k -> v[k] == x, 1:length(v))) ||
             (1 <= result <= length(v) && v[result] == x)
    for i in 1:length(v)
        @invariant all(k -> v[k] != x, 1:i-1)
        @decreases length(v) - i
        if v[i] == x
            return i
        end
    end
    return 0
end
```

```
$ bin/vjl verify examples/basics/Find.jl
verified: find(::Vector{Int64}, ::Int64)
```

A verified function terminates on every input that meets `@requires`. It returns a
result meeting `@ensures` and changes only what `@modifies` permits, unless Julia runs
out of memory or stack. [TRUST.md](TRUST.md) states the guarantee exactly and lists what
it relies on.

## Installation

| Requirement | Version |
| --- | --- |
| Linux | x86-64 |
| Julia | 1.13.4 |
| elan, git, curl | any |
| bubblewrap, `timeout`, `prlimit` | in `/usr/bin` or `/bin` |
| Memory, disk | 8 GiB; 5 GB plus 7 GB for Mathlib's build cache |

```sh
scripts/install.sh --bin-dir ~/.local/bin
vjl doctor
```

The installer builds the Lean library and the checker, installs the Julia package and
verifies `examples/basics/Abs.jl`. It skips finished steps, so rerunning it repairs an
installation. `--install-elan` and `--install-julia DIR` fetch missing toolchains;
`--with-nemo` and `--with-hecke` add the packages some examples need. See `--help`.

Verdicts run proofs in a bubblewrap sandbox, so they need Linux with unprivileged user
namespaces. `check` uses the sandbox too; where it cannot start, `check` warns and runs the
proof with your permissions, as an editor opened on `vjl gen` output does, so read a proof
from someone else first. On Ubuntu 24.04, load the AppArmor profile shipped in
`apparmor-profiles`:

```sh
sudo apparmor_parser -r -T /usr/share/apparmor/extra-profiles/bwrap-userns-restrict
```

Elsewhere, use the container:

```sh
podman build -t vjl .
podman run --rm --security-opt 'unmask=/proc/*' -v "$PWD:/work:Z" vjl verify X.jl X.lean
```

Docker needs `--security-opt seccomp=unconfined --security-opt apparmor=unconfined
--security-opt systempaths=unconfined`. The build arguments `MATHLIB_CACHE=0`,
`WITH_NEMO=0` and `WITH_HECKE=1` change what the image contains.

To run annotated code in plain Julia, `Pkg.develop(path = "compiler")` and add
`using VJL`. The annotations do nothing at run time.

## Usage

| Command | Effect |
| --- | --- |
| `vjl verify X.jl [X.lean]` | The verdict, with the proof file or the automatic proof. |
| `vjl check X.jl [X.lean]` | Lean's messages and the open goals, from the proof run in the sandbox. Not a verdict. `--module M` checks one proof module; `--all` shows every message. |
| `vjl proof X.jl` | Print the automatic proof as a starting proof file. |
| `vjl emit X.jl` | Print the generated Lean module: the program, the contracts and `Claims`. |
| `vjl gen X.jl` | Write the generated module to `.lake/gen/Gen/X.lean` for an editor. |
| `vjl primitives X.jl` | List the Julia methods each call resolved to and their Lean operations. |
| `vjl doctor` | Check the installation. |

| Verdict | Exit | Meaning |
| --- | --- | --- |
| `verified: f(::T, ...)` | 0 | The claims hold. |
| `rejected: ...` | 1 | The proof failed or the program is not supported; the message says why. |
| `infrastructure-error: ...` | 2 | No verdict. Run `vjl doctor`. |

| Variable | Effect |
| --- | --- |
| `VJL_JULIA` | Julia executable (default `julia`) |
| `VJL_TIMEOUT` | Seconds per sandboxed step (default 600) |
| `VJL_MEMORY` | GiB per sandboxed step (default 64) |
| `VJL_STACK` | MiB of stack per Lean thread in a sandboxed step (default 256); the memory limit counts every thread's reservation |
| `VJL_TIMING=1` | Print the time of each stage |
| `VJL_CACHE` | Directory of `vjl check`'s builds and of package verdicts (default `.lake/check` in the checkout) |

## Contracts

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

### Meaning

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

### Expressions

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
  [Spec.jl](contracts/src/Spec.jl) defines them in Julia. `issorted(v)` on a
  vector of integers is Julia's.
* Calls to `@spec` functions.

Rejected: generators over several iterators (nest them), functions the program redefines,
names that clash with a local variable, parameter or contract operation, a parameter the
method reassigns (use `old(x)`), macros, and a vector nested three deep
(`Vector{Vector{Vector{Int64}}}`), inside the elements of a vector, inside a mutable struct or
a returned tuple, or in a global. A vector of vectors, and a tuple or immutable struct
argument holding vectors, can be read.

### Real numbers

`VjlReal(x)` is the exact real value of an integer or a finite `Float64`. Arithmetic with a
`VjlReal` operand is real arithmetic, so `VjlReal(x + y)` includes the rounding of the
addition and `VjlReal(x) + y` does not. The real operations are `+ - * /`, `abs`,
nonnegative integer powers, comparisons and `gamma` (Mathlib's `Real.Gamma`). `all` and
`any` also range over `closedinterval(lo, hi)`.

```julia
@requires q > 0 && 0 <= p <= q
@ensures abs(VjlReal(result) / 2^96 - gamma(1 + VjlReal(p) / q)) <= VjlReal(1) / 2^55
```

### Libraries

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

### Generic methods

Keep a method's own signature and list the concrete calls to verify:

```julia
function wordlimit(x::T) where {T <: Unsigned}
    @ensures result == typemax(T)
    return typemax(T)
end

@instance wordlimit(::UInt16)
@instance wordlimit(::UInt64)
```

## Proofs

When automation leaves goals open, `verify` prints each one with its hypotheses and its
name. For `add(a, b) = a + b` with `@ensures result == a + b`, the open goal
`add.entry.overflow.add(a,b)` asks for `IntTy.i64.InRange (a + b)`, and
`@requires typemin(Int64) <= a + b <= typemax(Int64)` closes it.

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
it. `julia test/case_names.jl X.jl X.lean` rewrites the cases of a proof and its local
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
`decide p = true`. `julia test/hyp_names.jl X.jl X.lean` rewrites a proof that fetches
hypotheses by statement, `have h : T := by with_reducible assumption`, to use these names.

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
`vjl check examples/algorithms/Inflate.jl examples/algorithms/Inflate.lean --module Inflate.LittabP`.
Messages appear as each goal is elaborated. `vjl check` and a rejected verdict show the first error
of each goal, then the number of errors by module and kind; they leave out deprecation
warnings and linter output, which never fail a proof. `vjl check --all` shows every message.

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

Contracts that make proofs short:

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

## Supported Julia

Calls must resolve to modelled primitives or to other supported code:

* functions, multiple dispatch, recursion, closures, callable structs, higher-order
  functions, varargs, keyword arguments, and calls resolved at run time;
* `if`, `while`, `for`, `break`, `continue`, `&&`, `||`, `?:`;
* `try`, `catch`, `finally`, `throw`, `error`, `rethrow`, and the type and fields of
  exceptions raised by supported operations;
* fixed-width integers, `BigInt`, `Bool`, `Float64`, `String` literals, comparison,
  concatenation and length, ranges, `@enum` constants, tuples, structs, globals;
* vectors, including vectors of vectors and of mutable structs: indexing, slices, `push!`,
  `pop!`, `append!`, `empty!`, `copy`, `fill`, `zeros`, `reverse`, `reverse!`, `vcat`,
  `map`, `sum`, `maximum`, `minimum`, `first`, `last`, `in`, `==`, `sort!` on integers,
  iteration;
* dense matrices of integers, `Bool` and `Float64` through `fill` and `reshape`;
* `Dict` with fixed-width integer keys and values, including `haskey` and `get`.

Anything else, including `ccall`, comprehensions and most string functions, is rejected
when the program is compiled. A `ccall` can be given a `@library` contract.

Each of these operations has a symbolic rule, so its result appears in the goals in the
words of the contracts: `sum(v)` as `v.sum`, `reverse(v)` as `v.reverse`, `x in v` as
`x ∈ v`, `a == b` on integer vectors as `a = b`, `first(v)` and `last(v)` as `v⟦1⟧` and
`v⟦v.length⟧` with a `bounds` obligation, and `length(s)` of a string as `strChars 0 s`.
`maximum(v)` and `minimum(v)` give a fresh value with the facts `maximum_mem` and
`maximum_bound` (`minimum_mem`, `minimum_bound`) and a `bounds` obligation that `v` is not
empty. A signed `sum`, a range's `length` and a string's `length` carry an `overflow`
obligation; an unsigned `sum` wraps. `Vector{T}(undef, n)` with `BigInt`, `String` or
struct elements has no rule: its cells hold `#undef`, which the symbolic state of a vector
cannot represent, so a function that allocates one leaves an `unsupported` goal.

## Editor support

`bin/vjl-lsp` is a language server for programs and their proof files. It runs the Julia
language server (LanguageServer.jl) for `.jl` files and Lean's server (`lake serve` in the
checkout) for `.lean` files, passes their answers through and adds what VJL knows. Like a
proof file it is untrusted: it never gives a verdict, and its `verify` and `check` commands
run `bin/vjl`. To analyse a Julia file with VJL annotations or `#>` lines it loads the file
in a separate Julia process, as `vjl emit` does, which runs the file's top-level code; it
leaves other Julia files to LanguageServer.jl.

```sh
scripts/install.sh --with-lsp --bin-dir ~/.local/bin     # vjl-lsp
scripts/install.sh --with-julia-ls                       # and LanguageServer.jl, pinned
```

The VS Code extension in `lsp/vscode` runs `bin/vjl-lsp` from the open folder or the
nearest folder above it that contains one, or from `vjl.server.path`. When that checkout
lacks Lean's packages, it asks once whether to install them and, if you agree, runs
`scripts/install.sh --with-lsp` (or `--with-julia-ls`) in a terminal and restarts the
server when it succeeds. **VJL: Set up** runs the same installation at any time. Until
then the Lean features are off and `verify` and `check` report the missing packages. The
launchers find Julia through juliaup and select its 1.13 channel when the default Julia
is another version, and they bring the checkout's Julia environments up to date when a
`Project.toml` changes.

The extension keeps its state in the status bar. The VJL item spins while the server
starts (the first start installs and precompiles VJL, which takes minutes), then shows
which servers run; clicking it lists the VJL actions. Work in progress, such as verifying
or evaluating `#>` lines, shows beside it. Opening a file with contracts shows each stage of
its analysis there and in the code lens of each function, from starting the Julia worker
through translating the contracts to Lean; the inferred types appear as inlay hints before
the translation ends. After `verify` or `check` a second item shows
the verdict, and a rejection opens the full report beside the editor. The server's log
goes to the output channel *VJL Language Server*, which never opens by itself.

The evaluation box is a web view that VS Code places between the lines of code through its
proposed `editorInsets` API. VS Code offers proposed APIs only to extensions that a user
allows on the command line or in `argv.json`; the extension enables the proposal for
itself when it starts, which the VS Code versions it was tested on (up to 1.150) accept.
Should a later version refuse, the first box asks whether to add
`"enable-proposed-api": ["vjl.vjl"]` to `~/.vscode/argv.json`, which takes effect after VS
Code restarts. For the same reason the extension cannot be published on the Marketplace.

| In a `.jl` file | |
| --- | --- |
| Diagnostics | The compiler's `unsupported` message at the contract clause, function or line it concerns, and errors raised while loading the program, as you type. |
| Hover | On a function: its contract, docstring, generated Lean (`f.requires`, `f.ensures`, `f.spec`, `f.Claim`) and the `#>` lines that call it. On a `@spec` function: its Lean meaning. On a variable or call: the types Julia infers. On `@requires`, ..., `old`, `result`, `bit`, `lsb_bits`, `slice`, `VjlReal`: the text of this README. |
| Evaluation | A line `#> e` evaluates `e` with Julia and with the meaning of contracts in Lean, and shows both in an inlay hint at the end of the line, again after each edit, without saving; hovering the line shows the full table. For a call of a function with a contract, Julia runs the function and both evaluate each `@requires` and `@ensures` on its arguments and result. The hint flags disagreement, as for `#> add(typemax(Int64), 1)` when `add` ensures `result == a + b`: the code wraps, the contract does not. `undefined` marks a contract expression without a value, such as an index out of bounds. In VS Code, the code lens on a `@spec` function or contract (`▶ Check contract on f(…)`) opens a box under the definition that asks for a call of its signature, with the function's name and parentheses filled in and the cursor between them; Enter evaluates it, the box waits for the result and shows the verdict and a table of each clause as written with its Julia and Lean values, Escape closes it, and the newest call shows on top. The code action on a selection evaluates it in such a box at once. *keep as #> line* writes a call into the file. |
| Completion | Contract annotations, contract and loop invariant snippets, `all`, `any`, `count` and `sum` templates, `old`, `result`, the `VJL.Spec` vocabulary and the program's `@spec` functions. |
| Inlay hints | The inferred type of each local variable where it is first assigned. |
| Code lens, actions | The generated module, written to `.lake/gen/Gen/X.lean` as by `vjl gen` and opened in a tab of its own; `verify`; a contract or loop invariant to fill in. |

| In a `.lean` proof file | |
| --- | --- |
| Goals | The server writes the generated module that the proof imports before Lean opens the proof, and when the program is saved it writes the module again and reopens the proof. Once Lean has elaborated the file, a note on `vjl_verify` lists the goals it leaves and counts those without a `case`; its code lens adds `case «name» =>` stubs. |
| Hover | Tactics and commands, with the text of this README. A goal name, with its kind, its function and the Julia statement it comes from: the goal's `@L` line, or its loop or contract clause. A loop name, with the compiler's `vjl_loop` template. |
| Definition | From a goal, loop or function name to the Julia source. |
| Completion, actions | The automatic proof (`vjl proof`) for a file without `vjl_program`; the `vjl_loop` template of each loop and the `vjl_spec` of each helper that the file lacks; `case` stubs for open goals; tactics. |

| Initialization option | Environment | Default |
| --- | --- | --- |
| `juliaLanguageServer` | `VJL_LSP_JULIA_LS` | LanguageServer.jl from `lsp/julia-ls` when installed; a command, or `false` for none |
| `leanServer` | `VJL_LSP_LEAN` | `lake serve`, run in the checkout, when its Lean packages are installed; a command, or `false` for none |
| `typeHints` | | `true` |

In a package with a `vjl/` directory, a saved source file is analysed in the package's own
environment, as `vjl emit --package` does, by a Julia process that loads the package once and
stays open: `#>` lines and the evaluation box run the saved file there. When a file under
`src/`, the project or the manifest of the package, or of a package it uses by path, changes,
a new process loads the package again. The proof `vjl/A/b.lean` belongs to `src/A/b.jl`: its
goals, hovers and definitions refer to that file, and the server writes `Gen.P.A.b` before
Lean opens the proof. Every Lean file in `vjl/` sees what `vjl check --package` sees: before
Lean opens it, the server runs `vjl prepare --package`, which writes the generated module and
builds the modules the file imports from the package's `vjl/`, its dependencies' `vjl/` and
`proofs/` into `.lake/editor`, which is on the search path of Lean's server. Saving a Lean
file of the package rebuilds them and reopens its other open proofs; saving a source file does
so when the generated module changed.

Turn off the editor's own Julia and Lean servers. With `leanServer` set to `false`, an
editor can keep its own Lean server, such as the infoview of the Lean extension for VS
Code; the server then gives all of the above except the goals. `lsp/vscode` is a minimal VS
Code extension: run `npm install` in it and install it from that directory. In Neovim 0.11:

```lua
vim.lsp.config('vjl', { cmd = { 'vjl-lsp' }, filetypes = { 'julia', 'lean' }, root_markers = { 'lakefile.toml' } })
vim.lsp.enable('vjl')
```

`julia test/run.jl lsp` starts the server and checks its answers over stdio;
`julia test/run.jl lsp-julia-ls` does the same with LanguageServer.jl.

## Packages

A Julia package carries its contracts in its own source and its proofs in a `vjl/`
directory. It depends only on the light package `VJLContracts` (in `contracts/`), which
exports the annotations and costs nothing at run time: the markers inline away, and the
contracts are stored in each module's `__vjl__` registry, so they survive precompilation.

```julia
module Combinat
using VJLContracts

"""The sum `1 + 2 + ... + n`."""
function triangular(n::Int64)
    @requires 0 <= n < 2^31
    @ensures result == n * (n + 1) ÷ 2
    ...
end
end
```

| Command | Effect |
| --- | --- |
| `vjl init DIR` | Add `VJLContracts` to the package, a `vjl/` directory, a test that verifies the package and a CI workflow. |
| `vjl verify --package DIR` | Load the package with `using` from its own environment and verify every source file that has contracts. `--file F` limits it to some files; `--no-cache` replays every proof. |
| `vjl emit\|proof\|gen --package DIR [FILE]` | The generated module or the automatic proof of a file; `proof --write` writes skeletons for files without a proof. |
| `vjl check --package DIR FILE` | The open goals of a file's proof. |
| `vjl prepare --package DIR FILE.lean` | For an editor: write the generated module of a Lean file of `vjl/` and build the modules it imports into `.lake/editor`. |
| `vjl instances --package DIR [--run SCRIPT]` | `@instance` lines for the concrete calls of generic methods with contracts that the precompile workload, and `SCRIPT`, make. |

Each source file `src/A/b.jl` of package `P` is verified on its own, as the Lean module
`Gen.P.A.b`, by the proof `vjl/A/b.lean` if there is one and the automatic proof
otherwise. Functions in submodules are verified with the file they are written in and
reported by their full name. A call to a function with a contract in another file or in a
dependency goes through its contract. The verdict lists each such contract as proved in
this run, when its file's proof checks (VJL replays the dependency's proofs too), or as
assumed:

```
verified: Tournament.games(::Int64)   src/rounds.jl:6 (automatic proof)
verified: Tournament.total_games(::Vector{Int64})   src/standings.jl:16 (vjl/standings.lean)
relying on 4 contracts proved in this run:
  Combinat.first_index(::Vector{Int64}, ::Int64)   Combinat/src/search.jl:6
  ...
Tournament: 2 of 2 files with contracts verified
```

A contract of another file counts as proved only when the kernel also checks its bridge:
a generated theorem that the library contract the caller assumes follows from the
specification the callee's proof establishes (TRUST.md, Packages). The report lists a
contract whose bridge fails, or whose arguments carry symbols or structs, as assumed.

A file whose generated module, proof and proof imports are unchanged since a verdict reuses
it. A proof imports the modules of a package's `vjl/` under the package's name, its own as
well as a dependency's: in `Orbmod2`, `import Orbmod2.Library` is `vjl/Library.lean`. It may
also import modules from `proofs/`. `vjl verify --package` writes `vjl/receipt.tsv`, the
methods each verdict relied on, and `VJLContracts.check_environment(P)` reports those that
the running process would no longer call, for example after a later package redefined one.
`vjl init` adds to `test/runtests.jl`:

```julia
@test VJLContracts.verify_package(Combinat)
@test isempty(VJLContracts.check_environment(Combinat))
```

`examples/packages/` holds example packages: `Tournament` relies on `Combinat`, and
`ZZUnits` and `Orbmod2` (Hecke's orbits of integer matrices, with 31 proof modules) on the
library contracts of `NemoContracts`. [TRUST.md](TRUST.md) says what a package verdict
means.

## Examples

`examples/` holds verified programs in three groups. `basics/` shows the language, one
feature per program (`Find`, `Swap`, `SumTo`, `Fact`, `Exceptions`, `Dictionary`,
`MatrixStorage`, ...). `algorithms/` verifies real algorithms, and `Nemo/` verifies functions
of the Nemo library. `contracts/` holds the library contracts for Nemo and Hecke that
several examples include; their Lean laws are in `proofs/Nemo`. The examples in
`algorithms/` and `Nemo/`:

| Example | Verifies |
| --- | --- |
| `Inflate` | A raw DEFLATE decoder, equal to a reference semantics of the format on every input |
| `Gamma64` | Gamma for every `Float64`: relative error 2^-52 plus 2^-1075 absolute, and IEEE special values |
| `SpougeGamma` | Gamma(n/2) by Spouge's formula with explicit error bounds |
| `SchreierSims` | Group membership and group order by the Schreier-Sims algorithm |
| `ReedSolomon` | Four Reed-Solomon decoders over GF(256) |
| `FrequencyNormalisation` | Likelihood-optimal integer frequency allocation |
| `IsometryBacktrack` | Lattice isometry search against an exhaustive specification |
| `Convolution` | Nemo's polynomial convolution, using library contracts |
| `Schoof` | Schoof's point count of an elliptic curve over a prime field, proved equal to the number of points. `prepare` and `trace_residue` find the trace of Frobenius modulo odd primes from division polynomials, `root_degree` gives the count modulo 2, and `schoof` reconstructs the count. The proofs use the contracts for Nemo's integers, polynomials and residue rings and Hecke's division polynomials in `examples/contracts/Nemo` and `examples/contracts/Hecke`; the mathematics is in `proofs/NumberTheory` |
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

## How it works

```
X.jl   --> Julia (parse, lower, infer) --> compiler/ --> Gen.X: IR, contracts, Claims
X.lean --> sandboxed Lean --> vjl-export --> vjl-check (kernel replay) --> verdict
```

Julia parses the program and infers its types. The compiler resolves every call to a
modelled primitive, a compiled method or a library contract, and generates a Lean module
whose `Claims` states the contracts against the interpreter in `lean/Vjl/Model/`. A proof
of `Claims` is compiled in a sandbox, exported as text, and replayed by the kernel against
the separately generated statement.

A contract means `Expr.denote` of its tree in
[Contract.lean](lean/Vjl/Model/Contract.lean). That function is strict: it computes a value
even where it is undefined, so running it would never finish on `all(k -> k < 3,
1:typemax(Int64))`. `Expr.run` in [ContractRun.lean](lean/Vjl/Proof/ContractRun.lean)
evaluates in Julia's order instead (arguments left to right up to the first undefined one,
a condition before the value it guards, one branch of `?:`, `&&` and `||`, `all` and `any`
up to the first deciding element), and the kernel proves `Expr.Agree.run_eq`: it equals the
meaning wherever each call's runner agrees with its method. Every `@spec` function gets a
runner `Specs.f.run` and the theorem `Specs.f.run_eq`, which the tactic `vjl_runs` proves.
`test/contracts.jl` evaluates each contract with `Expr.run`, proves in the same file that
the trees agree, and compares the results with Julia, including a batch that must finish
within ten seconds.

| Path | Contents |
| --- | --- |
| `bin/vjl`, `scripts/` | Command line, installer, `doctor` |
| `bin/vjl-lsp`, `lsp/` | Language server (untrusted) |
| `compiler/src/` | Julia to IR and contracts to Lean (trusted) |
| `lean/Vjl/Model/` | IR, interpreter, primitives, meaning of contracts (trusted) |
| `lean/VjlCheck.lean` | Kernel replay of exported proofs (trusted) |
| `lean/Vjl/Proof/` | Verification conditions, their soundness proof, tactics |
| `proofs/` | Shared mathematics for proofs, using Mathlib |
| `examples/` | Programs, contracts and proofs |
| `test/` | `julia test/run.jl` runs the quick suite, `--full` everything |

## License

Copyright (c) 2026 Kamila Szewczyk. VJL is free software under the
[GNU Affero General Public License, version 3](LICENSE). Source excerpts from other
projects in `examples/` keep the licenses their README files name.
