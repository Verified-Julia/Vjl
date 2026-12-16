# Packages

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
library contracts of `NemoContracts`. [TRUST.md](../TRUST.md) says what a package verdict
means.
