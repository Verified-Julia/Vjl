<p align="center"><img src="https://github.com/Verified-Julia/Vjl-Media/blob/main/vjl-logo/vjl-logo.svg" alt="VJL" width="240"></p>

# VJL

VJL proves that Julia functions meet their contracts. It translates a function, as Julia
has typed it, into a program for an interpreter written in Lean, and accepts a proof that
the program meets its contract only if the Lean kernel checks it. A verified function
terminates on every input that meets `@requires`. It returns a result meeting `@ensures`.

```julia
function add(a::Int64, b::Int64)
    @requires typemin(Int64) <= a + b <= typemax(Int64)
    @ensures result == a + b
    return a + b
end
```

```
$ vjl verify Add.jl
verified: add(::Int64, ::Int64)
```

## Installation

VJL runs in a Podman container on x86-64 Linux:

```sh
git clone https://github.com/Verified-Julia/Vjl.git
cd Vjl
podman build -t vjl .
alias vjl='podman run --rm --security-opt "unmask=/proc/*" -v "$PWD:/work:Z" vjl'
vjl doctor
```
See [docs/installation.md](docs/installation.md) for other installation methods.

When installed, start out with the [quickstart](docs/quickstart.md).

## License

Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders. VJL is free software under the
[GNU Affero General Public License, version 3](LICENSE). Source excerpts from other
projects in `examples/` keep the licenses their `upstream/NOTICE` files name.
