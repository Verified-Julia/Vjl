# Commands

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
