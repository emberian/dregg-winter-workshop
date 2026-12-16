#!/usr/bin/env bash
# Run from the root of a warm Linux build host using consistent warm artifacts.
set -euo pipefail
umask 077
export DSIG_THREADS=2 RAYON_NUM_THREADS=2
d=${DEPS:-deps}
libs=${LIBS:-next}
cpu=${CPUS:-6,8}
p=docs/notes/market-verify-batch
if [[ "${1:-}" == "--summary" && $# == 3 ]]; then
    one=$2
    two=$3
elif [[ $# == 0 ]]; then
    tmp=$(mktemp -d "${TMPDIR:-/tmp}/market-verify-batch.XXXXXXXX")
    echo "Private fixture workspace: $tmp"
    dark=("$d"/libdark_3pc_core-*.rlib)
    if [[ -z "${DARK_3PC:-}" && ${#dark[@]} != 1 ]]; then
        echo 'Select a matching dark_3pc_core rlib using DARK_3PC.' >&2
        exit 1
    fi
    rustc +1.99.1 --edition=2021 -C codegen-units=1 -C opt-level=2 -C strip=debuginfo \
        -Ldependency="$d" -Ldependency="$libs" -Ldependency="${EXTRA_LIBS:-disruption/build}" \
        --extern "dark_3pc_core=${DARK_3PC:-${dark[0]}}" \
        --extern "dreggference_node=$libs/libdreggference_node.rlib" \
        --extern "dreggference_wire=$libs/libdreggference_wire.rlib" \
        --extern "panzk_zkvm=$libs/libpanzk_zkvm.rlib" "$p.rs" -o "$tmp/probe"
    DSIG_THREADS=1 RAYON_NUM_THREADS=1 taskset -c "$cpu" "$tmp/probe" "$tmp/jobs" | tee "$tmp/one"
    pins=$(sed -n 's/^paid-pins //p' "$tmp/one")
    taskset -c "$cpu" "$tmp/probe" "$tmp/jobs" --recheck "$pins" | tee "$tmp/two"
    one=$tmp/one
    two=$tmp/two
else
    echo "usage: $0 [--summary ONE-THREAD-LOG TWO-THREAD-LOG]" >&2
    exit 2
fi
python3 - "$one" "$two" <<'PYTHON'
import re, sys
from pathlib import Path

def comparison(serial, paired):
    # Per-completion equivalents of cohort wall times. For the hypothetical
    # second arrival we model g between zero and one serial service time.
    s, p = serial / 8, paired / 4
    return s, p, 2 * s - p, 1.5 * s - p

def bound(gap, s):
    return f"g < {min(s,gap)/1000:.2f} ms" if gap > 0 else "no nonnegative gap"

# A blended minimum would hide the different scheduling verdicts here.
assert comparison(800, 700) == (100, 175, 25, -25)
assert comparison(480, 800) == (60, 200, -80, -110)
logs = [Path(path).read_text() for path in sys.argv[1:]]
paid = re.findall(r"^paid-pins (.+)$", logs[0], re.M)
checked = re.findall(r"^checked-pins (.+)$", logs[1], re.M)
if paid or checked:
    if len(paid) != 1 or paid != checked or not re.fullmatch(r"[a-f0-9]{64}(?:,[a-f0-9]{64}){7}", paid[0]):
        raise SystemExit("Different or incomplete ordered packet pins")
else:
    print("Historical logs without pins. Packet identity unconfirmed.")
for workers, result in enumerate(logs, 1):
    path = sys.argv[workers]
    labels = re.findall(r"^workers (\d+)$", result, re.M)
    medians = re.findall(r"^median us \[(\d+), (\d+)\]$", result, re.M)
    if labels != [str(workers)] or len(medians) != 1:
        raise SystemExit(f"Expected one complete workers={workers} run in {path}")
    s, p, finish, mean = comparison(*map(int, medians[0]))
    print(f"workers={workers}, median cohort wall time divided by count: serial {s/1000:.2f} ms per job, paired {p/1000:.2f} ms per pair")
    print(f"Modeled last completion: {bound(finish,s)}. Modeled mean latency: {bound(mean,s)}.")
    print("Ready throughput schedule:", "pair" if finish > 0 else "serial")
PYTHON
