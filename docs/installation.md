# Installation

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
