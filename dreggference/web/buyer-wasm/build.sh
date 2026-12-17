#!/bin/sh
# Run with the workspace toolchain and rustup target wasm32-wasip1.
set -eu
cd "$(dirname "$0")"
export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$PWD/target}"
cargo build --locked --release --target wasm32-wasip1 -j2
out=../public/confidential-buyer
mkdir -p ../public
cp "$CARGO_TARGET_DIR/wasm32-wasip1/release/confidential-buyer.wasm" "$out.wasm"
digest=$(shasum -a 256 "$out.wasm")
digest=${digest%% *}
printf '{"sha256": "%s"}\n' "$digest" > "$out.json"
printf '%s.wasm  %s bytes  %s\n' "$out" "$(wc -c < "$out.wasm")" "$digest"
