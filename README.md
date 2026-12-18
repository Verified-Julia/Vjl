<p align="center"><img src="https://github.com/Verified-Julia/Vjl-Media/blob/main/vjl-logo/vjl-logo.svg" alt="VJL" width="240"></p>

# VJL

VJL proves that Julia functions meet their contracts. It translates a function, as Julia
has typed it, into a program for an interpreter written in Lean, and accepts a proof that
the program meets its contract only if the Lean kernel checks it. A verified function
terminates on every input that meets `@requires`. It returns a result meeting `@ensures`.
Other macros, such as `@invariant` and `@decreases`, provide more functionality and flexibility.

```julia
function divmod(a::Int64, b::Int64)
    @requires a >= 0 && b > 0
    @ensures a == result[1] * b + result[2] && 0 <= result[2] < b
    q = 0
    r = a
    while r >= b
        @invariant a == q * b + r && b <= r && q >= 0 && q + r <= a
        @decreases r
        r -= b
        q += 1
    end
    return (q, r)
end
```

```sh
$ vjl verify examples/basics/DivMod.jl
verified: divmod(::Int64, ::Int64)
```

## Installation

VJL runs in a Podman container on x86-64 Linux:

```sh
git clone https://github.com/Verified-Julia/Vjl.git
cd Vjl
podman build -t vjl .
alias vjl='podman run --rm --security-opt "unmask=/proc/*" --security-opt label=type:container_engine_t -v "$PWD:/work:Z" vjl'
vjl doctor
```

Users of Ubuntu 24.04 and later usually need to adjust their AppArmor profile for VJL. For instructions on how to do this and for other installation methods, see [docs/installation.md](docs/installation.md).

When installed, start out with the [quickstart](docs/quickstart.md).

## License

Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders. VJL is free software under the
[GNU Affero General Public License, version 3](LICENSE). Source excerpts from other
projects in `examples/` keep the licenses their `upstream/NOTICE` files name.
