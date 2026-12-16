#!/bin/bash
# Uses existing release artifacts. To build them from the workspace root,
# run cargo build --release --locked -p panzk-voleith -p panzk-xorand.
# Set PANZK_DEPS to select a different release/deps directory.
set -euo pipefail
cd "$(dirname "$0")/../../.."
deps=${PANZK_DEPS:-${CARGO_TARGET_DIR:-target}/release/deps}
source_file=docs/notes/epoch-mpc/panzk_probe.rs
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export DSIG_THREADS=${DSIG_THREADS:-2} RAYON_NUM_THREADS=${RAYON_NUM_THREADS:-2}

# Multiple builds may coexist with stale dependency hashes. Check metadata
# before linking. Fat LTO lets rustc consume bitcode-only release artifacts.
shopt -s nullglob
for vole in "$deps"/libpanzk_voleith-*.rlib; do
    for xor in "$deps"/libpanzk_xorand-*.rlib; do
        args=(--edition=2024 "-Ldependency=$deps" --extern "panzk_voleith=$vole"
              --extern "panzk_xorand=$xor" "$source_file")
        if rustc "${args[@]}" --emit=metadata -o "$work/test.rmeta" 2>"$work/errors"; then
            printf 'Using %s and %s\n' "$vole" "$xor"
            rustc "${args[@]}" -Copt-level=2 -Clto=fat -Ccodegen-units=1 -o "$work/probe"
            "$work/probe"
            exit 0
        fi
    done
done
if [[ -s "$work/errors" ]]; then cat "$work/errors" >&2; fi
echo "No compatible PanZK artifacts under $deps. Check PANZK_DEPS or build from the workspace root." >&2
echo "cargo build --release --locked -p panzk-voleith -p panzk-xorand" >&2
exit 1
