# Supported Julia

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
