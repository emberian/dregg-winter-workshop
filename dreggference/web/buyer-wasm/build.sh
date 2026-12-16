#!/bin/sh
# Run with the workspace toolchain and rustup target wasm32-wasip1.
set -eu
cd "$(dirname "$0")"
export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$PWD/target}"
cargo build --locked --release --target wasm32-wasip1 -j2
python3 - "$CARGO_TARGET_DIR/wasm32-wasip1/release/confidential-buyer.wasm" <<'PY'
import hashlib, json, pathlib, sys
data = pathlib.Path(sys.argv[1]).read_bytes()
out = pathlib.Path("../public/confidential-buyer.wasm")
out.write_bytes(data)
manifest = {"sha256": hashlib.sha256(data).hexdigest()}
out.with_suffix(".json").write_text(json.dumps(manifest) + "\n")
print(f"{out}  {len(data)} bytes  {manifest['sha256']}")
PY
