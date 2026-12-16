# Example packages

Ordinary Julia packages that carry VJL contracts. `Tournament` depends on `Combinat`
and relies on its verified contracts; `ZZUnits` and `Orbmod2` rely on the library contracts
of `NemoContracts`.

```
Combinat/
  Project.toml            depends on VJLContracts by path
  src/Combinat.jl         the module; includes the files below
  src/specs.jl            @spec fact_spec, @spec below, with docstrings
  src/counting.jl         factorial_big (recursion), triangular (loop with @invariant),
                          midpoint (generic, with @instance for Int32 and Int64)
  src/search.jl           first_index, count_below: need vjl/search.lean
  src/Perms/Perms.jl      submodule Combinat.Perms
  src/Perms/inverse.jl    Perms.first_index, relying on Combinat.first_index
  vjl/search.lean         proof of src/search.jl
  vjl/Laws.lean           a lemma that Tournament's proof imports as Combinat.Laws
  test/runtests.jl        unit tests, then VJLContracts.verify_package and check_environment
Tournament/
  src/rounds.jl           games and middle_seat, relying on Combinat.triangular and midpoint
  src/standings.jl        rank_of (relies on Combinat.first_index), total_games (relies on
                          games from the other file)
  vjl/standings.lean      proof of src/standings.jl
  test/runtests.jl
```

Each source file with contracts is verified on its own. Its proof is the file of the same
path under `vjl/`, or the automatic proof when there is none; `vjl proof --package DIR FILE`
prints a starting point and `--write` saves it.

```sh
julia --project=examples/packages/Tournament -e 'using Pkg; Pkg.instantiate()'
vjl verify --package examples/packages/Tournament
julia --project=examples/packages/Tournament -e 'using Pkg; Pkg.test()'
```

`vjl verify --package` loads the package from its own environment, so its dependencies must
be installed (`Pkg.instantiate()`), and verifies the dependency files whose contracts the
package relies on as well. The report lists those contracts as proved in this run, or as
assumed when a dependency's proof does not check:

```
vjl: checking the proof of Combinat.counting, whose contracts Tournament relies on
vjl: checking that the contracts Tournament.rounds assumes follow from those Combinat.counting proves
vjl: checking the proof of Combinat.search, whose contracts Tournament relies on
vjl: checking that the contracts Tournament.standings assumes follow from those Combinat.search proves
vjl: checking that the contracts Tournament.standings assumes follow from those Tournament.rounds proves
verified: Tournament.games(::Int64)   src/rounds.jl:6 (automatic proof)
verified: Tournament.middle_seat(::Int32, ::Int32)   src/rounds.jl:17 (automatic proof)
verified: Tournament.rank_of(::Vector{Int64}, ::Int64)   src/standings.jl:6 (vjl/standings.lean)
verified: Tournament.total_games(::Vector{Int64})   src/standings.jl:16 (vjl/standings.lean)
relying on 4 contracts proved in this run:
  Combinat.first_index(::Vector{Int64}, ::Int64)   Combinat/src/search.jl:6
  Combinat.midpoint(::Int32, ::Int32)              Combinat/src/counting.jl:36
  Combinat.triangular(::Int64)                     Combinat/src/counting.jl:19
  Tournament.games(::Int64)                        src/rounds.jl:6
Tournament: 2 of 2 files with contracts verified
```

`NemoContracts` turns the library contracts of `examples/contracts/Nemo` into a package: its
source includes those files, and its `vjl/` links to their Lean laws in `proofs/Nemo`, so
proofs downstream import the Lean laws as `NemoContracts.ZZRingElemComparison`. `ZZUnits` is
`examples/Nemo/UnitInverse.jl` as a package that depends on it. All of `NemoContracts`'
contracts are `@library`, so they are listed as assumed:

```
verified: ZZUnits.unit_inverse(::Nemo.ZZRingElem)   src/ZZUnits.jl:14 (vjl/ZZUnits.lean)
assuming 4 library contracts:
  Nemo.ZZRingElem(::Int64)          examples/contracts/Nemo/ZZRingElem.jl:9
  cmp(::Nemo.ZZRingElem, ::Int64)   examples/contracts/Nemo/ZZRingElemComparison.jl:5
  ...
```

Library contracts are named after their methods, so `vjl/ZZUnits.lean` closes
`lib_cmp__ZZRingElem__i64.Realizable`, the same goal as `examples/Nemo/UnitInverse.lean`.

A contract of another file is proved only with its bridge, a generated theorem, checked
like a proof, that the library contract the caller assumes follows from the callee's
specification; the `checking that the contracts ... follow` lines above are the bridges.

`Orbmod2` is Hecke's orbit enumeration (`examples/packages/Orbmod2/README.md`). Its one file
with contracts, `src/Algorithm.jl`, is the unit `Orbmod2.Algorithm`; `vjl/Algorithm.lean`
proves it with 31 modules beside it, which import one another as `Orbmod2.Library` and so
on and work in the namespace `Orbmod2.Algorithm` of the generated module. The matrix model,
`matrix_encoding` and the contracts of `nrows`, `ncols`, `getindex` and `isodd` come from
`NemoContracts`; `vjl/Library.lean` proves that the last four are realizable
(`lib_AbstractAlgebra_number_of_rows__ZZMatrix.Realizable` and so on). In an editor,
`bin/vjl-lsp` builds the modules a proof imports first, so `vjl/Algorithm.lean` opens with
its imports resolved:

```
verified: Orbmod2.orbmod2(::Type{UInt64}, ::Vector{Nemo.ZZMatrix})   src/Algorithm.jl:125 (vjl/Algorithm.lean)
...
assuming 4 library contracts:
  AbstractAlgebra.number_of_columns(::Nemo.ZZMatrix)   examples/contracts/Nemo/ZZMatrix.jl:12
  AbstractAlgebra.number_of_rows(::Nemo.ZZMatrix)      examples/contracts/Nemo/ZZMatrix.jl:7
  getindex(::Nemo.ZZMatrix, ::Int64, ::Int64)          examples/contracts/Nemo/ZZMatrix.jl:17
  isodd(::Nemo.ZZRingElem)                             examples/contracts/Nemo/ZZRingElem.jl:53
Orbmod2: 1 of 1 file with contracts verified
```

A second run reuses the verdicts of unchanged files. `test/packages.jl` copies these
packages, precompiles them into a fresh depot, verifies them, and checks that a false
contract, a changed source after a cached verdict, a dependency with a broken proof and a
method redefined after verification are caught.
