#!/bin/bash
# Praxis (ePrint 2026/2971) encrypt/decrypt of a one-block SHA-256 preimage statement at the paper's
# Table 4 parameters, using the independent Rust backend
# github.com/matthewdgreen/praxis-witness-encryption at a pinned commit, plus the DPF-PIR scan bench.
#
#   WORKDIR=<new or empty directory> AIKWUA_REV=<commit> bash run_praxis.sh
#
# Optional: WRAP="swarm-build" (or any command prefix) for the builds, PIN_CPU=<n> to pin the scan.
# Every check below exits nonzero on failure; the script never deletes anything outside its run dir.
set -euo pipefail
: "${WORKDIR:?set WORKDIR to a new or empty scratch directory}"
: "${AIKWUA_REV:?set AIKWUA_REV to the aikwua commit to test}"
PWE_REV=7962a47
WRAP=${WRAP:-}
export WORKDIR
mkdir -p "$WORKDIR"; cd "$WORKDIR"

fetch() {  # fetch URL DIR REV: clone or reuse, and refuse a dirty or mismatched checkout
    local url=$1 dir=$2 rev=$3
    [ -d "$dir" ] || git clone -q "$url" "$dir"
    git -C "$dir" fetch -q
    git -C "$dir" checkout -q "$rev"
    if [ -n "$(git -C "$dir" status --porcelain --untracked-files=no)" ]; then
        echo "FAIL: $dir has local modifications" >&2; exit 1
    fi
}
fetch https://github.com/matthewdgreen/praxis-witness-encryption pwe "$PWE_REV"
fetch https://github.com/emberian/aikwua aikwua "$AIKWUA_REV"

export RUSTUP_TOOLCHAIN=${RUSTUP_TOOLCHAIN:-1.99.1}
(cd pwe/native && RUSTFLAGS='-C target-cpu=native' $WRAP cargo build --release --locked -q)
echo '== DPF-PIR scan (single thread)'
(cd aikwua/probe/we/pir-scan && RUSTFLAGS='-C target-cpu=native' CARGO_TARGET_DIR="$WORKDIR/pir-target" $WRAP cargo build --release -q)
if [ -n "${PIN_CPU:-}" ]; then taskset -c "$PIN_CPU" "$WORKDIR/pir-target/release/pir-scan"; else "$WORKDIR/pir-target/release/pir-scan"; fi

BIN=$WORKDIR/pwe/native/target/release/praxis-native
P=$WORKDIR/pwe/native/parameters/paper-sizing.json
R=$(mktemp -d "$WORKDIR/run.XXXXXX")
echo "== run directory $R"

echo '== admissibility (the backend repository'"'"'s exact checker, paper certificate)'
python3 -I - <<'PY'
import os, sys, json, types
W = os.environ['WORKDIR']
pkg = types.ModuleType('praxis'); pkg.__path__ = [W + '/pwe/praxis']; sys.modules['praxis'] = pkg  # skip __init__ (needs py_ecc)
from fractions import Fraction as F
from praxis.parameters import Parameters
from praxis import security as S
p = Parameters(**json.load(open(W + '/pwe/native/parameters/paper-sizing.json')))
theta = F(2**20 - 1, 2**221)
cert = json.load(open(W + '/pwe/research/security/paper-certificate.json'))['constants']
inverse_ok = lambda N: all(S.inverse_checks(N, cert).values())
# Our statement: N = 26,525, n_c = 11,160 padded to 11,165, F_max = 1.
assert S.necessary_dimension_check(26525, 100)['not_ruled_out_by_this_check']
r = S.generic_checks(26525, 11165, 1, p, theta)
assert all(r['checks'].values()), r['checks']
assert inverse_ok(26525)
# The certificate's reach: exactly the paper's N.
assert inverse_ok(391693) and not inverse_ok(391694)
print('admissible at N = 26,525; certificate holds up to N = 391,693 and fails at 391,694')
PY

echo '== statement'
python3 aikwua/probe/we/sha256_bqs.py "$R/sha"
python3 -I - "$R" <<'PY'
import sys
r = sys.argv[1]
w = bytearray(open(r + '/sha.witness', 'rb').read()); w[600] ^= 1
open(r + '/bad.witness', 'xb').write(w)
PY
head -c 32 /dev/urandom > "$R/msg"
"$BIN" estimate 26525 11165 1 "$P"
export PRAXIS_THREADS=${PRAXIS_THREADS:-8} PRAXIS_RAM_GIB=24 PRAXIS_DISK_GIB=60

echo '== encrypt'
/usr/bin/time -v "$BIN" encrypt "$R/sha.bqs" "$R/msg" "$R/ct" "$P" 2> "$R/enc.time"
grep -E "Elapsed|Maximum resident|User time|System time" "$R/enc.time"
ls -l "$R/ct"

echo '== decrypt with the honest witness'
/usr/bin/time -v "$BIN" decrypt "$R/sha.bqs" "$R/sha.witness" "$R/ct" "$R/out" "$P" 2> "$R/dec.time"
grep -E "Elapsed|Maximum resident|User time" "$R/dec.time"
if ! cmp -s "$R/msg" "$R/out"; then echo "FAIL: decrypted plaintext differs" >&2; exit 1; fi
echo 'ROUNDTRIP OK'

echo '== decrypt with one flipped witness bit (the engine'"'"'s witness pre-check, not a security test)'
if "$BIN" decrypt "$R/sha.bqs" "$R/bad.witness" "$R/ct" "$R/out2" "$P" 2> "$R/bad.err"; then
    echo "FAIL: a non-satisfying witness decrypted" >&2; exit 1
fi
tail -1 "$R/bad.err"
rm -f "$R/ct"
echo DONE
