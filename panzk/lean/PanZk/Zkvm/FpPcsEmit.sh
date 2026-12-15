#!/bin/bash
# Build only the opening emitter and its optional parent from a warm
# panzk-zkvm-emit on the workshop Mac. Keep every new object local.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
cd "$here/../.."
rsp=.lake/build/bin/panzk-zkvm-emit.rsp
head -1 "$rsp" | grep -q '/ZkvmEmit.c.o.export"' || {
    echo 'Expected a warm panzk-zkvm-emit response file.' >&2
    exit 1
}
dest=${1:?specify an existing output directory}
dest=$(cd "$dest" && pwd)
work=$(mktemp -d "$dest/build.XXXXXXXX")
trap 'rm -rf -- "$work"' EXIT
trap 'exit 129' HUP
trap 'exit 130' INT
trap 'exit 143' TERM
export LEAN_NUM_THREADS=2

# Lean resolves a module at the first search root containing its package.
# Provide a sparse overlay only for the seven modules rebuilt here.
python3 - "$work" <<'PY'
import pathlib, sys
src = pathlib.Path(".lake/build/lib/lean/PanZk").resolve()
dst = pathlib.Path(sys.argv[1]) / "PanZk"
(dst / "Zkvm").mkdir(parents=True)
for branch in ("", "Zkvm"):
    for file in (src / branch).iterdir():
        out = dst / branch / file.name
        if out.exists() or file.name.split(".")[0] in {
            "FpPcs", "GuestRoutes", "FpPcsLink", "FpBank", "FpRaggedCore", "FpBankPower", "FixedPointSemVmVerifier"
        }:
            continue
        out.symlink_to(file)
PY

for name in FpBank FpRaggedCore FpBankPower GuestRoutes FpPcsLink FixedPointSemVmVerifier FpPcs; do
    lake env sh -c '
        export LEAN_PATH="$1:$LEAN_PATH"
        lean -j2 -o "$1/PanZk/Zkvm/$2.olean" -c "$1/$2.c" "PanZk/Zkvm/$2.lean"
    ' sh "$work" "$name"
    lake env leanc -O1 -c -o "$work/$name.o" "$work/$name.c"
done
sed -E '1d; /\/(FpBank|FpRaggedCore|FpBankPower|GuestRoutes|FpPcsLink|FixedPointSemVmVerifier|FpPcs)\.c\.o\.export"/d' "$rsp" > "$work/emitter.rsp"
MACOSX_DEPLOYMENT_TARGET=99.0 "$(lean --print-prefix)/bin/clang" \
    -o "$work/emit-fp-pcs" "$work"/*.o @"$work/emitter.rsp"
# Same filesystem. Publish the complete executable in one rename.
python3 -c 'import os, sys; os.replace(*sys.argv[1:])' "$work/emit-fp-pcs" "$dest/emit-fp-pcs"
