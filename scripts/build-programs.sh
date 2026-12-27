#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-or-later
# The Rust programs of a `--vault checks` network, the same bytes from every directory and machine.
#   scripts/build-programs.sh [<checkout>]      by default the one that this script is in
# Each program is a Cargo workspace whose libraries lie beside it. Cargo hashes the absolute path of such a library into the names of its symbols, and those order the code: one commit built in two
# directories is two programs. So this builds in a mount namespace of its own, in which the checkout is always at /mnt/repo and Cargo's home at /mnt/cargo. Linux on x86-64, with user namespaces.
set -euo pipefail
root=$(cd "${1:-$(dirname "$0")/..}" && pwd -P); cargo_home=$(cd "${CARGO_HOME:-$HOME/.cargo}" && pwd -P)
case "$root/ $cargo_home/" in /mnt/*|*' /mnt/'*) echo "neither the checkout nor Cargo's home may be under /mnt" >&2; exit 2 ;; esac
ns=(unshare --mount); [ "$(id -u)" = 0 ] || ns=(unshare --map-root-user --mount)
exec "${ns[@]}" bash -euo pipefail -c '
  mount -t tmpfs none /mnt; mkdir /mnt/repo /mnt/cargo
  mount --bind "$1" /mnt/repo; mount --bind "$2" /mnt/cargo
  export CARGO_HOME=/mnt/cargo; unset CARGO_TARGET_DIR RUSTFLAGS CARGO_ENCODED_RUSTFLAGS RUSTC_WRAPPER CARGO_BUILD_RUSTC_WRAPPER
  cd /mnt/repo
  for p in solana-squared-sbf dsig-solana-sbf; do (cd dsig-v2/crates/$p && cargo build-sbf --arch v3 -- --locked); done
  sha256sum dsig-v2/crates/solana-squared-sbf/target/deploy/solana_squared_sbf.so dsig-v2/crates/dsig-solana-sbf/target/deploy/dsig_solana_sbf.so
' _ "$root" "$cargo_home"
