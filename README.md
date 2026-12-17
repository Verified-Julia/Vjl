<p align="center"><img src="https://github.com/Verified-Julia/Vjl-Media/blob/main/vjl-logo/vjl-logo.svg" alt="VJL" width="240"></p>

# VJL

VJL proves that Julia functions meet their contracts. It translates a function, as Julia
has typed it, into a program for an interpreter written in Lean, and accepts a proof that
the program meets its contract only if the Lean kernel checks it. A verified function
terminates on every input that meets `@requires`. It returns a result meeting `@ensures`.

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
$ vjl verify examples/basics/Find.jl
verified: find(::Vector{Int64}, ::Int64)
```

## Installation

VJL runs in a container, built with Podman on x86-64 Linux:

```sh
git clone https://github.com/Verified-Julia/Vjl.git
cd Vjl
podman build -t vjl .
alias vjl='podman run --rm --security-opt "unmask=/proc/*" -v "$PWD:/work:Z" vjl'
vjl doctor
```

The alias runs `vjl` on the files below the current directory.
[docs/installation.md](docs/installation.md) describes an installation without a
container.

## Documentation

Start with the [quickstart](docs/quickstart.md).

| File | Contents |
| --- | --- |
| [docs/commands.md](docs/commands.md) | Commands, verdicts and environment variables |
| [docs/contracts.md](docs/contracts.md) | Annotations and the meaning of contracts |
| [docs/proofs.md](docs/proofs.md) | Goals, proof files and tactics |
| [docs/supported-julia.md](docs/supported-julia.md) | The Julia that VJL compiles |
| [docs/packages.md](docs/packages.md) | Verifying a Julia package |
| [docs/editor.md](docs/editor.md) | Language server and editors |
| [docs/examples.md](docs/examples.md) | The verified programs in `examples/` |
| [docs/architecture.md](docs/architecture.md) | How it works and where the code is |

## License

Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders. VJL is free software under the
[GNU Affero General Public License, version 3](LICENSE). Source excerpts from other
projects in `examples/` keep the licenses their `upstream/NOTICE` files name.
