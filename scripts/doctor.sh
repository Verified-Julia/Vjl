#!/bin/sh
# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

set -u
here=$(CDPATH='' cd -P -- "$(dirname -- "$0")" && pwd) || exit 2
. "$here/common.sh"
root=$(CDPATH='' cd -P -- "$here/.." && pwd) || exit 2
use_elan_home

failed=0
ok() { printf 'ok   %s\n' "$*"; }
warn() { printf 'warn %s\n' "$*"; }
bad() { printf 'FAIL %s\n' "$*"; failed=1; }

os=$(uname -s)
arch=$(machine)
case $os/$arch in
    Linux/x86_64 | Linux/aarch64) ok "platform: $os $arch" ;;
    Darwin/*) warn "platform: macOS: emit, proof and check work; verify needs Linux (bubblewrap), use the container" ;;
    *) warn "platform: $os $arch is not tested" ;;
esac

ok "vjl $(project_version "$root") at $root"
[ "$(project_version "$root")" = "$(lake_version "$root")" ] ||
    bad "version: compiler/Project.toml says $(project_version "$root"), lakefile.toml says $(lake_version "$root")"

julia=$(julia_cmd)
select_julia_channel "$julia" "$JULIA_VERSION"
if command -v "$julia" >/dev/null 2>&1; then
    jv=$("$julia" --startup-file=no -e 'print(VERSION)' 2>/dev/null)
    case $jv in
        "$JULIA_VERSION") ok "julia $jv ($(command -v "$julia"))" ;;
        1.13.*) bad "julia $jv: a verifier verdict requires Julia $JULIA_VERSION (set VJL_JULIA to its executable)" ;;
        *) bad "julia $jv: VJL needs Julia 1.13 (set VJL_JULIA, or scripts/install.sh --install-julia)" ;;
    esac
else
    bad "julia: '$julia' not found (install Julia $JULIA_VERSION, set VJL_JULIA, or scripts/install.sh --install-julia)"
fi

want=$(toolchain "$root")
if command -v elan >/dev/null 2>&1; then
    if elan toolchain list 2>/dev/null | grep -q "^$want"; then
        ok "lean toolchain $want"
    else
        bad "lean toolchain $want is not installed (elan toolchain install $want); without it elan downloads it on first use"
    fi
elif command -v lean >/dev/null 2>&1; then
    case $(lean --version 2>/dev/null) in
        *"${want#*:v}"*) ok "lean $(lean --version | head -n 1) (no elan)" ;;
        *) bad "lean: $(lean --version | head -n 1) is not $want" ;;
    esac
else
    bad "lean: neither elan nor lean found (install elan, or scripts/install.sh --install-elan)"
fi

packages=$root/.lake/packages
if [ -h "$packages" ] && [ ! -e "$packages" ]; then
    bad "lean packages: $packages is a symbolic link to a missing directory ($(readlink -- "$packages"))"
elif [ ! -d "$packages/mathlib" ]; then
    bad "lean packages: not fetched (scripts/install.sh, or lake exe cache get)"
else
    ok "lean packages in $packages"
    if [ -f "$packages/mathlib/.lake/build/lib/lean/Mathlib.olean" ]; then
        ok "mathlib build cache"
    else
        warn "mathlib build cache missing: proofs that import Mathlib will not compile (lake exe cache get)"
    fi
    if command -v lake >/dev/null 2>&1; then
        if (cd "$root" && lake build --no-build Vjl Vjl:shared Vjl.Proof.Logic vjl-check vjl-export >/dev/null 2>&1); then
            ok "Vjl, its proof layer and vjl-check are built and up to date"
        else
            bad "Vjl, its proof layer or vjl-check is not built or out of date (lake build Vjl Vjl:shared Vjl.Proof.Logic vjl-check vjl-export)"
        fi
    fi
fi

if command -v "$julia" >/dev/null 2>&1; then
    if "$julia" --project="$root/compiler" --startup-file=no -e 'using VJL' >/dev/null 2>&1; then
        ok "julia package VJL loads"
    else
        bad "julia package VJL does not load (julia --project=compiler -e 'using Pkg; Pkg.resolve(); Pkg.instantiate()')"
    fi
    if "$julia" --project="$root/compiler" --startup-file=no -e 'exit(Base.find_package("Nemo") === nothing ? 1 : 0)' >/dev/null 2>&1; then
        ok "Nemo is available (the Nemo examples, such as examples/Nemo/Convolution.jl)"
    else
        warn "Nemo is not installed: the Nemo examples, such as examples/Nemo/Convolution.jl, will not compile (scripts/install.sh --with-nemo)"
    fi
    if "$julia" --project="$root/compiler" --startup-file=no -e 'exit(Base.find_package("Hecke") === nothing ? 1 : 0)' >/dev/null 2>&1; then
        ok "Hecke is available (examples/algorithms/Schoof.jl)"
    else
        warn "Hecke is not installed: examples/algorithms/Schoof.jl will not compile (scripts/install.sh --with-hecke)"
    fi
fi

for tool in timeout prlimit; do
    if [ -x "/usr/bin/$tool" ] || [ -x "/bin/$tool" ]; then
        ok "$tool"
    else
        bad "$tool: not in /usr/bin or /bin, where the sandbox looks for it (coreutils, util-linux)"
    fi
done
if ! command -v bwrap >/dev/null 2>&1; then
    bad "bubblewrap (bwrap) is not installed: verify cannot run"
elif sandbox_probe >/dev/null 2>&1; then
    ok "sandbox: bubblewrap $(bwrap --version 2>/dev/null | sed 's/^bubblewrap //') can create its namespaces"
else
    bad "sandbox: bubblewrap cannot start: $(sandbox_probe 2>&1 | tail -n 1)"
    sandbox_hint
fi

if [ -r /proc/meminfo ]; then
    mem=$(awk '/^MemTotal:/ { print int($2 / 1048576) }' /proc/meminfo)
    if [ "$mem" -lt 8 ]; then
        warn "memory: ${mem} GiB; proofs that import Mathlib need several GiB"
    else
        ok "memory: ${mem} GiB"
    fi
fi

tmp=${TMPDIR:-/tmp}
if [ ! -d "$tmp" ] || [ ! -w "$tmp" ]; then
    bad "temporary directory $tmp is not writable (set TMPDIR)"
elif [ "$os" = Linux ]; then
    probe=$(mktemp "$tmp/vjl-doctor.XXXXXXXX")
    if [ -n "$probe" ] && printf '#!/bin/sh\nexit 0\n' > "$probe" &&
        chmod 700 "$probe" && "$probe" 2>/dev/null; then
        ok "temporary directory $tmp supports the private checker"
    else
        bad "cannot execute a private checker in $tmp (set TMPDIR to a writable, executable filesystem)"
    fi
    [ -z "$probe" ] || rm -f -- "$probe"
else
    ok "temporary directory $tmp is writable"
fi

if [ "$failed" = 0 ]; then
    echo "vjl doctor: ready"
else
    echo "vjl doctor: not ready"
fi
exit "$failed"
