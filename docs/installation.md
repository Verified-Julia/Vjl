# Installation

VJL runs natively on Linux or in a container. Verdicts run proofs in a sandbox;
see [Sandbox requirements](#sandbox-requirements) if `vjl doctor` reports that the sandbox cannot start.

## Container

```sh
podman build -t vjl .
alias vjl='podman run --rm --security-opt "unmask=/proc/*" --security-opt label=type:container_engine_t -v "$PWD:/work:Z" vjl'
vjl doctor
```

The options let bubblewrap work inside the container so that verdicts
can run proofs in a bubblewrap sandbox

When using Docker instead of Podman, you will need
`--security-opt seccomp=unconfined --security-opt apparmor=unconfined
--security-opt systempaths=unconfined`. The build arguments `MATHLIB_CACHE=0`,
`WITH_NEMO=0` and `WITH_HECKE=1` change what the image contains.

## Sandbox requirements

Ubuntu 24.04 and later restrict unprivileged user namespaces through AppArmor.

- Native installation: load the profile shipped in the `apparmor-profiles` package:

  ```sh
  sudo apparmor_parser -r -T /usr/share/apparmor/extra-profiles/bwrap-userns-restrict
  ```

- Container: lift the restriction on the host, as VJL's CI does:

  ```sh
  sudo sysctl -w kernel.apparmor_restrict_unprivileged_userns=0
  ```

  This applies to all programs and lasts until the next reboot.

On Debian, `sysctl kernel.unprivileged_userns_clone` must be 1. On any distribution,
`sysctl user.max_user_namespaces` must be greater than 0.

## Native installation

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
