# Quickstart

These steps assume the `vjl` alias from the [README](../README.md#installation) and a shell
in the checkout.

## Verify an example

```sh
vjl verify examples/basics/Find.jl
```

```
verified: find(::Vector{Int64}, ::Int64)
```

## Write a contract

Save this as `Add.jl`:

```julia
function add(a::Int64, b::Int64)
    @ensures result == a + b
    return a + b
end
```

`vjl verify Add.jl` rejects it and prints the open goal `add.entry.overflow.add(a,b)`, which
asks for `IntTy.i64.InRange (a + b)`: the code wraps on overflow, the contract does not. A
precondition closes it:

```julia
function add(a::Int64, b::Int64)
    @requires typemin(Int64) <= a + b <= typemax(Int64)
    @ensures result == a + b
    return a + b
end
```

```
verified: add(::Int64, ::Int64)
```

## Write a proof

Most functions need no proof file. When a goal needs more than a better contract, start
from the automatic proof and work on the goals `check` shows:

```sh
vjl proof X.jl > X.lean
vjl check X.jl X.lean
vjl verify X.jl X.lean
```
