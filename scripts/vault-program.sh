#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-or-later
# The vault program of a commit, to the same bytes wherever it is built:  scripts/vault-program.sh [<commit>] [<file to write>]
#
# Cargo puts the absolute path of a crate that lies outside of the program's workspace into the names of its symbols, and with them their order changes. So the compiler sees the commit's files at one place,
# /dregg-winter-workshop, in a mount namespace of its own (`bwrap`, of Bubblewrap; Linux on x86-64). It needs the Solana tools below on PATH, and prints the program's sha256. To compare with what runs:
#   solana -ud program dump <program address> there.so && sha256sum there.so
set -euo pipefail
TOOLS="cargo-build-sbf 4.0.0 platform-tools v1.53 rustc 1.89.0"
cd "$(dirname "$0")/.."
commit=$(git rev-parse --verify "${1:-HEAD}^{commit}") out=${2:-}
has=$(cargo-build-sbf --version | paste -sd' ' -)
[ "$has" = "$TOOLS" ] || { echo "vault-program: this is $has, and the program is built with $TOOLS" >&2; exit 2; }
command -v bwrap > /dev/null || { echo "vault-program: needs bwrap (Bubblewrap)" >&2; exit 2; }
work=$(mktemp -d); trap 'rm -rf "$work"' EXIT
git archive "$commit" dsig-v2 Cargo.toml Cargo.lock rust-toolchain.toml | tar -x -C "$work"
binds=()
for d in /*; do case $d in /dev|/proc|/tmp|/lost+found) ;; *) binds+=(--dev-bind "$d" "$d") ;; esac; done
bwrap --tmpfs / "${binds[@]}" --dev /dev --proc /proc --tmpfs /tmp --bind "$work" /dregg-winter-workshop --unsetenv CARGO_TARGET_DIR --unsetenv RUSTFLAGS --setenv RUSTC_WRAPPER "" \
  --chdir /dregg-winter-workshop/dsig-v2/crates/solana-squared-sbf cargo-build-sbf --arch v3 -- --locked >&2
so=$work/dsig-v2/crates/solana-squared-sbf/target/deploy/solana_squared_sbf.so
[ -z "$out" ] || cp "$so" "$out"
echo "$(sha256sum < "$so" | cut -d' ' -f1)  the vault program of $commit, $(stat -c %s "$so") bytes"
