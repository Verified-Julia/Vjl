<p align="center"><img src="https://github.com/Verified-Julia/Vjl-Media/blob/main/vjl-logo/vjl-logo.svg" alt="VJL" width="240"></p>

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

`@requires`, `@ensures` and `@modifies` come first in a function body; `@invariant` and
`@decreases` belong to a loop or a recursion. `@spec` defines a function for use in
contracts, `@library` states a contract for a function VJL does not compile, and
`@instance` names a concrete signature of a generic method to verify. Three rules decide
what a contract means:

* Integer arithmetic in contracts is exact. `a + b` on `Int64` arguments wraps in the code
  but not in the contract, so a function returning `a + b` needs a precondition that keeps
  the sum in range.
* A contract must be defined: no index out of bounds, division by zero, conversion that
  does not fit, or negative exponent. Guard with `&&`, as in
  `1 <= i <= length(v) && v[i] > 0`.
* An argument not listed in `@modifies` has the same contents on return.

[docs/contracts.md](docs/contracts.md) describes every annotation, the expressions a
contract may use, real numbers (`VjlReal`), library contracts and generic methods.

## Proofs

Most functions need no proof file. When automation leaves goals open, `verify` prints each
one with its hypotheses and its name. For `add(a, b) = a + b` with
`@ensures result == a + b`, the open goal `add.entry.overflow.add(a,b)` asks for
`IntTy.i64.InRange (a + b)`, and `@requires typemin(Int64) <= a + b <= typemax(Int64)`
closes it. A goal that needs more than a better contract is proved in a proof file, which
is ordinary Lean and is not trusted. Start one from the automatic proof:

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

[docs/proofs.md](docs/proofs.md) explains the names of goals and hypotheses, the
declarations and tactics, the automation budget and how to model a `@spec` function in
Lean.

## Supported Julia

Calls must resolve to modelled primitives or to other supported code:

* functions, multiple dispatch, recursion, closures, callable structs, higher-order
  functions, varargs, keyword arguments, and calls resolved at run time;
* `if`, `while`, `for`, `break`, `continue`, `&&`, `||`, `? :`;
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

## Editor support

`bin/vjl-lsp` is a language server for programs and their proof files. It shows the
compiler's `unsupported` messages, contracts and generated Lean on hover, and the open
goals of a proof, and it evaluates `#> e` lines with Julia and with the Lean meaning of
contracts. Like a proof file it is untrusted and never gives a verdict.

```sh
scripts/install.sh --with-lsp --bin-dir ~/.local/bin     # vjl-lsp
scripts/install.sh --with-julia-ls                       # and LanguageServer.jl, pinned
```

The VS Code extension is in a repository of its own,
[Vjl-Vscode](https://github.com/Verified-Julia/Vjl-Vscode).
[docs/editor.md](docs/editor.md) lists the features, the options and the setup for other
editors.

## Packages

A Julia package carries its contracts in its own source and its proofs in a `vjl/`
directory. It depends only on the light package `VJLContracts` (in `contracts/`), which
exports the annotations and costs nothing at run time.

```sh
vjl init DIR
vjl verify --package DIR
```

Each source file is verified on its own, and a call into another file or a dependency goes
through the callee's contract. [docs/packages.md](docs/packages.md) describes the commands,
the report and the cache; [TRUST.md](TRUST.md) says what a package verdict means.

## Examples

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

| Path | Contents |
| --- | --- |
| `bin/vjl`, `scripts/` | Command line, installer, `doctor`, tools that rename cases and hypotheses in proofs |
| `bin/vjl-lsp`, `lsp/` | Language server (untrusted) |
| `contracts/` | `VJLContracts`, the annotations as a light package for verified packages |
| `compiler/src/` | Julia to IR and contracts to Lean (trusted) |
| `lean/Vjl/Model/` | IR, interpreter, primitives, meaning of contracts (trusted) |
| `lean/VjlCheck.lean` | Kernel replay of exported proofs (trusted) |
| `lean/Vjl/Proof/` | Verification conditions, their soundness proof, tactics |
| `proofs/` | Shared mathematics for proofs, using Mathlib |
| `examples/` | Programs, contracts and proofs |
| `docs/` | Reference for contracts, proofs, packages and the editor |
| `test/` | `julia test/run.jl` runs the quick suite, `--full` everything |

## License

Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders. VJL is free software under the
[GNU Affero General Public License, version 3](LICENSE). Source excerpts from other
projects in `examples/` keep the licenses their `upstream/NOTICE` files name.
