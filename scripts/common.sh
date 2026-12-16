# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

JULIA_VERSION=1.13.4
JULIA_SHA256_x86_64=cf1658f13b91facccd57d41464d7125a0e48a1d24f49062d71532d04d4ec4130
JULIA_SHA256_aarch64=d1814cb51e49a1ecd0c95ff0e4ac267ec5ddaba051f5eed2d866d55e40274de5
ELAN_VERSION=4.2.3
ELAN_SHA256_x86_64=df0b2b3a439961ffcbb3985214365ffe40f49bc871df04dff268c7d8e21ca8b2
ELAN_SHA256_aarch64=cb69af0803b04157bc30201c29c12fca882bb3ad8b43476b8d2d3064810bc3ac
NEMO_VERSION=0.57.1
HECKE_VERSION=0.41.0

use_elan_home() {
    command -v lake >/dev/null 2>&1 && return 0
    elan_bin=${ELAN_HOME:-$HOME/.elan}/bin
    if [ -x "$elan_bin/lake" ]; then
        PATH=$elan_bin:$PATH
        export PATH
    fi
}

julia_cmd() {
    if [ -z "${VJL_JULIA:-}" ] && ! command -v julia >/dev/null 2>&1 && [ -x "$HOME/.juliaup/bin/julia" ]; then
        printf '%s\n' "$HOME/.juliaup/bin/julia"
        return
    fi
    printf '%s\n' "${VJL_JULIA:-julia}"
}

julia_minor() {
    "$1" --startup-file=no --version 2>/dev/null | grep -q " ${2:-1\.13}\."
}

select_julia_channel() {
    [ -z "${VJL_JULIA:-}${JULIAUP_CHANNEL:-}" ] || return 0
    command -v "$1" >/dev/null 2>&1 || return 0
    juliaup=$(dirname -- "$(command -v "$1")")/juliaup
    [ -x "$juliaup" ] || juliaup=$(command -v juliaup 2>/dev/null) || return 0
    julia_minor "$1" && return 0
    for channel in "$2" 1.13; do
        if JULIAUP_CHANNEL=$channel julia_minor "$1"; then
            JULIAUP_CHANNEL=$channel
            export JULIAUP_CHANNEL
            return 0
        fi
    done
    [ "${3:-0}" = 1 ] || return 0
    step "adding Julia $2 to juliaup"
    "$juliaup" add "$2" || return 0
    JULIAUP_CHANNEL=$2
    export JULIAUP_CHANNEL
}

project_version() {
    sed -n 's/^version *= *"\(.*\)"/\1/p' "$1/compiler/Project.toml"
}

lake_version() {
    sed -n 's/^version *= *"\(.*\)"/\1/p' "$1/lakefile.toml"
}

toolchain() {
    tr -d ' \n\r' < "$1/lean-toolchain"
}

machine() {
    case $(uname -m) in
        x86_64 | amd64) echo x86_64 ;;
        aarch64 | arm64) echo aarch64 ;;
        *) uname -m ;;
    esac
}

sha256_of() {
    if command -v sha256sum >/dev/null 2>&1; then
        sha256sum "$1" | cut -d ' ' -f 1
    else
        shasum -a 256 "$1" | cut -d ' ' -f 1
    fi
}

fetch() {
    url=$1 out=$2 sum=$3
    if command -v curl >/dev/null 2>&1; then
        curl -fsSL --retry 3 -o "$out" "$url" || return 1
    elif command -v wget >/dev/null 2>&1; then
        wget -q -O "$out" "$url" || return 1
    else
        echo "neither curl nor wget is installed" >&2
        return 1
    fi
    got=$(sha256_of "$out")
    if [ "$got" != "$sum" ]; then
        echo "checksum mismatch for $url: expected $sum, got $got" >&2
        rm -f "$out"
        return 1
    fi
}

sandbox_probe() {
    command -v bwrap >/dev/null 2>&1 || return 1
    set -- --unshare-all --die-with-parent --new-session --clearenv \
        --proc /proc --dev /dev --tmpfs /tmp
    for dir in /usr /lib /lib64 /bin /etc/alternatives; do
        [ -e "$dir" ] && set -- "$@" --ro-bind "$dir" "$dir"
    done
    bwrap "$@" --setenv PATH /usr/bin:/bin \
        timeout --kill-after=5 10 prlimit --as=1073741824 -- true
}

sandbox_hint() {
    if [ -f /run/.containerenv ] || [ -f /.dockerenv ]; then
        cat <<'EOF'
      This looks like a container. bubblewrap needs to create namespaces and mount
      /proc inside it. Run the container with
        podman run --security-opt unmask=/proc/* ...
        docker run --security-opt seccomp=unconfined --security-opt apparmor=unconfined \
                   --security-opt systempaths=unconfined ...
      (or --privileged). See README.md, "Installation".
EOF
    else
        cat <<'EOF'
      bubblewrap needs unprivileged user namespaces. Check
        sysctl kernel.unprivileged_userns_clone        (Debian: must be 1)
        sysctl user.max_user_namespaces                (must be > 0)
        sysctl kernel.apparmor_restrict_unprivileged_userns
      On Ubuntu with AppArmor restrictions enabled, an administrator can load
      the packaged bwrap-userns-restrict profile. See README.md, "Installation".
EOF
    fi
}

pinned_sha256() {
    eval "printf '%s\n' \"\${$1_SHA256_$2}\""
}
