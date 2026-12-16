#!/bin/sh
# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

set -eu
here=$(CDPATH='' cd -P -- "$(dirname -- "$0")" && pwd)
. "$here/common.sh"
root=$(CDPATH='' cd -P -- "$here/.." && pwd)

usage() {
    cat <<EOF
usage: scripts/install.sh [options]

Prepares this checkout of VJL: the Lean toolchain from lean-toolchain, the Lean
packages from lake-manifest.json and Mathlib's build cache, the library Vjl and
the checker vjl-check, and the Julia package in compiler/. Then verifies
examples/basics/Abs.jl. Each step is skipped when already done.

  --install-elan        install elan $ELAN_VERSION into \$ELAN_HOME (default ~/.elan)
                        if elan is not found
  --install-julia DIR   install Julia $JULIA_VERSION (official build, checksum
                        pinned) into DIR/julia-$JULIA_VERSION if julia is not found
  --bin-dir DIR         link vjl, and a Julia installed by --install-julia, into DIR
  --with-nemo           add Nemo $NEMO_VERSION to the default Julia environment,
                        for the examples that call Nemo, such as Convolution.jl
  --with-hecke          add Hecke $HECKE_VERSION for examples/algorithms/Schoof.jl
  --with-lsp            prepare the language server bin/vjl-lsp (lsp/) and link
                        it into --bin-dir
  --with-julia-ls       also install LanguageServer.jl, pinned by
                        lsp/julia-ls/Manifest.toml, which vjl-lsp runs for .jl files
  --no-mathlib-cache    skip 'lake exe cache get' (proofs importing Mathlib will
                        then not compile)
  --deps-only           stop after the toolchains, packages and caches (used by
                        Containerfile to cache them in a layer of their own)
  --smoke MODE          verify (default): bin/vjl verify examples/basics/Abs.jl;
                        check: bin/vjl check examples/basics/Abs.jl (no sandbox needed,
                        not a verdict); none
  -h, --help            this text

Environment: VJL_JULIA (the julia executable), ELAN_HOME, JULIA_DEPOT_PATH.
EOF
}

install_elan=0
julia_prefix=
bin_dir=
with_nemo=0
with_hecke=0
with_lsp=0
with_julia_ls=0
mathlib_cache=1
smoke=verify
deps_only=0
while [ $# -gt 0 ]; do
    case $1 in
        --install-elan) install_elan=1 ;;
        --install-julia) julia_prefix=${2:?--install-julia needs a directory}; shift ;;
        --bin-dir) bin_dir=${2:?--bin-dir needs a directory}; shift ;;
        --with-nemo) with_nemo=1 ;;
        --with-hecke) with_hecke=1 ;;
        --with-lsp) with_lsp=1 ;;
        --with-julia-ls) with_lsp=1; with_julia_ls=1 ;;
        --no-mathlib-cache) mathlib_cache=0 ;;
        --deps-only) deps_only=1 ;;
        --smoke) smoke=${2:?--smoke needs verify, check or none}; shift ;;
        -h | --help) usage; exit 0 ;;
        *) echo "unknown option: $1" >&2; usage >&2; exit 2 ;;
    esac
    shift
done
case $smoke in verify | check | none) ;; *) echo "--smoke: verify, check or none" >&2; exit 2 ;; esac

step() { printf '==> %s\n' "$*"; }
die() { printf 'error: %s\n' "$*" >&2; exit 1; }

os=$(uname -s)
arch=$(machine)
case $os/$arch in
    Linux/x86_64 | Linux/aarch64) ;;
    Linux/*) [ "$install_elan$julia_prefix" = 0 ] || die "--install-elan and --install-julia support x86_64 and aarch64 only" ;;
    Darwin/*) echo "note: on macOS, verify does not run (it needs bubblewrap); emit, proof and check do" ;;
    *) echo "note: $os $arch is not a tested platform" ;;
esac

packages=$root/.lake/packages
if [ -h "$packages" ] && [ ! -e "$packages" ]; then
    echo "note: replacing $packages, a symbolic link to a missing directory ($(readlink -- "$packages"))"
    rm -- "$packages"
fi

for tool in git curl; do
    command -v "$tool" >/dev/null 2>&1 || die "$tool is required (lake fetches packages with git, Mathlib's cache with curl)"
done

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT INT TERM

use_elan_home
if ! command -v elan >/dev/null 2>&1; then
    [ "$install_elan" = 1 ] || die "elan is not installed: install it (https://github.com/leanprover/elan) or pass --install-elan"
    [ "$os" = Linux ] || die "--install-elan supports Linux only; install elan from https://github.com/leanprover/elan"
    step "installing elan $ELAN_VERSION"
    sum=$(pinned_sha256 ELAN "$arch")
    fetch "https://github.com/leanprover/elan/releases/download/v$ELAN_VERSION/elan-$arch-unknown-linux-gnu.tar.gz" \
        "$tmp/elan.tar.gz" "$sum" || die "downloading elan failed"
    tar -xzf "$tmp/elan.tar.gz" -C "$tmp"
    "$tmp/elan-init" -y --no-modify-path --default-toolchain none >/dev/null
    PATH=${ELAN_HOME:-$HOME/.elan}/bin:$PATH
    export PATH
    command -v elan >/dev/null 2>&1 || die "elan was installed but is not on PATH"
fi

julia=$(julia_cmd)
select_julia_channel "$julia" "$JULIA_VERSION" 1
if ! command -v "$julia" >/dev/null 2>&1; then
    if [ -n "$julia_prefix" ]; then
        [ "$os" = Linux ] || die "--install-julia supports Linux only; install Julia with juliaup (https://julialang.org/downloads/)"
        mkdir -p "$julia_prefix"
        julia_prefix=$(CDPATH='' cd -P -- "$julia_prefix" && pwd)
        dest=$julia_prefix/julia-$JULIA_VERSION
        if [ ! -x "$dest/bin/julia" ]; then
            step "installing Julia $JULIA_VERSION into $dest"
            sum=$(pinned_sha256 JULIA "$arch")
            minor=${JULIA_VERSION%.*}
            [ "$arch" = x86_64 ] && jdir=x64 || jdir=aarch64
            fetch "https://julialang-s3.julialang.org/bin/linux/$jdir/$minor/julia-$JULIA_VERSION-linux-$arch.tar.gz" \
                "$tmp/julia.tar.gz" "$sum" || die "downloading Julia failed"
            tar -xzf "$tmp/julia.tar.gz" -C "$julia_prefix"
        fi
        julia=$dest/bin/julia
        if [ -n "$bin_dir" ]; then
            mkdir -p "$bin_dir"
            ln -sf "$julia" "$bin_dir/julia"
        fi
    else
        die "julia is not installed: install Julia $JULIA_VERSION (https://julialang.org/downloads/), set VJL_JULIA, or pass --install-julia DIR"
    fi
fi
jv=$("$julia" --startup-file=no -e 'print(VERSION)')
case $jv in
    1.13.*) ;;
    *) die "julia $jv: VJL needs Julia 1.13" ;;
esac
if [ "$jv" != "$JULIA_VERSION" ]; then
    if [ "$smoke" = verify ] && [ "$deps_only" = 0 ]; then
        die "a verifier verdict requires Julia $JULIA_VERSION; found $jv (set VJL_JULIA to the pinned executable)"
    fi
    echo "note: a verifier verdict requires Julia $JULIA_VERSION; this is $jv"
fi

tc=$(toolchain "$root")
step "Lean toolchain $tc"
elan toolchain list 2>/dev/null | grep -q "^$tc" || elan toolchain install "$tc"

cd "$root"
if [ "$mathlib_cache" = 1 ]; then
    step "Lean packages and Mathlib's build cache (lake exe cache get)"
    lake exe cache get
else
    step "Lean packages from lake-manifest.json"
    lake env true
fi

if [ "$with_nemo" = 1 ] || [ "$with_hecke" = 1 ]; then
    step "Julia packages for the selected examples"
    "$julia" --startup-file=no -e '
        using Pkg
        requested = [(name, VersionNumber(version)) for (enabled, name, version) in
            ((ARGS[1], "Nemo", ARGS[2]), (ARGS[3], "Hecke", ARGS[4])) if enabled == "1"]
        installed = Dict(d.name => d.version for d in values(Pkg.dependencies()) if d.is_direct_dep)
        if any(get(installed, name, nothing) != version for (name, version) in requested)
            Pkg.add([Pkg.PackageSpec(; name, version) for (name, version) in requested])
        end
        for (name, _) in requested
            Base.require(Main, Symbol(name))
        end' "$with_nemo" "$NEMO_VERSION" "$with_hecke" "$HECKE_VERSION"
fi

if [ "$deps_only" = 1 ]; then
    step "dependencies installed (--deps-only)"
    exit 0
fi

step "building Vjl, its proof layer and vjl-check"
lake build Vjl Vjl:shared Vjl.Proof.Logic vjl-check vjl-export

step "Julia package VJL"
"$julia" --project="$root/compiler" --startup-file=no -e 'using Pkg; Pkg.resolve(); Pkg.instantiate(); using VJL'

if [ "$with_lsp" = 1 ]; then
    step "language server vjl-lsp (lsp/)"
    "$julia" --project="$root/lsp" --startup-file=no -e 'using Pkg; Pkg.resolve(); Pkg.instantiate(); using VJLLanguageServer'
fi
if [ "$with_julia_ls" = 1 ]; then
    step "LanguageServer.jl for vjl-lsp (lsp/julia-ls/)"
    "$julia" --project="$root/lsp/julia-ls" --startup-file=no -e 'using Pkg; Pkg.instantiate(); using LanguageServer'
fi

if [ -n "$bin_dir" ]; then
    step "linking vjl into $bin_dir"
    mkdir -p "$bin_dir"
    ln -sf "$root/bin/vjl" "$bin_dir/vjl"
    if [ "$with_lsp" = 1 ]; then
        ln -sf "$root/bin/vjl-lsp" "$bin_dir/vjl-lsp"
    fi
fi

VJL_JULIA=$julia
export VJL_JULIA
case $smoke in
    verify)
        step "smoke test: bin/vjl verify examples/basics/Abs.jl"
        if ! sandbox_probe >/dev/null 2>&1; then
            echo "error: the sandbox (bubblewrap) cannot start: $(sandbox_probe 2>&1 | tail -n 1)" >&2
            sandbox_hint >&2
            echo "Everything else is installed; rerun with --smoke check to skip the sandboxed test." >&2
            exit 1
        fi
        out=$("$root/bin/vjl" verify "$root/examples/basics/Abs.jl" 2>&1) || true
        printf '%s\n' "$out"
        printf '%s\n' "$out" | grep -q '^verified: ' || die "the smoke test did not verify" ;;
    check)
        step "smoke test: bin/vjl check examples/basics/Abs.jl (not a verdict)"
        out=$("$root/bin/vjl" check "$root/examples/basics/Abs.jl" 2>&1) || true
        printf '%s\n' "$out"
        case $out in *"ok (not a verdict"*) ;; *) die "the smoke test failed" ;; esac ;;
esac

step "done; run bin/vjl doctor to check the installation"
