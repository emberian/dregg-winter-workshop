#!/usr/bin/env bash
# leanXMSS aggregation, dsig-agg against leanVM, on this machine: the same signer file through
# both, each at the given thread counts, prover and verifier as separate processes.
#
#     bench/run-eth-h2h.sh WORKDIR [N=1400] [THREADS="32 8"] [REPS=3]
#
# WORKDIR holds the signer file, the proofs, a leanVM clone at the pinned commit (for its own
# `leanvm-bench`, the source of its published numbers) and the log. Set SKIP_OFFICIAL=1 to skip
# that clone and run. Builds use `-C target-cpu=native`, as leanVM's own configuration does.
set -euo pipefail

work=${1:?usage: run-eth-h2h.sh WORKDIR [N] [THREADS] [REPS]}
n=${2:-1400}
threads=${3:-"32 8"}
reps=${4:-3}
here=$(cd "$(dirname "$0")" && pwd)
rev=$(sed -n 's/.*leanVM", rev = "\([0-9a-f]*\)".*/\1/p' "$here/eth-h2h/Cargo.toml" | head -1)
mkdir -p "$work"
work=$(cd "$work" && pwd)
export RUSTFLAGS="-C target-cpu=native"

{
    echo "== machine"
    uname -srm
    (lscpu 2>/dev/null | grep -E '^(Model name|CPU\(s\)|Thread|Core|Socket|Flags)' | sed 's/^Flags.*\(avx512f\).*/Flags: has avx512f/') || sysctl -n machdep.cpu.brand_string hw.ncpu
    (free -g 2>/dev/null | sed -n 2p) || true
    echo "dsig-v2 $(git -C "$here" rev-parse HEAD)  leanVM $rev  rustc $(rustc --version)"
    echo "== build"
    (cd "$here/eth-h2h" && cargo build --release 2>&1 | tail -1)
    (cd "$here/eth-h2h-ref" && cargo build --release 2>&1 | tail -1)
    ours="$here/eth-h2h/target/release/eth-h2h"
    theirs="$here/eth-h2h-ref/target/release/eth-h2h-ref"

    echo "== signers"
    [ -s "$work/signers-$n.bin" ] || "$ours" signers "$n" "$work/signers-$n.bin"
    "$ours" differential "$work/signers-$n.bin" 4000

    for t in $threads; do
        echo "== $n signatures, $t threads"
        for target in qrom128 classical128; do
            DSIG_TARGET=$target DSIG_THREADS=$t "$ours" prove "$work/signers-$n.bin" "$n" "$reps" "$work/dsig-proof-$n-$target.bin"
            DSIG_TARGET=$target DSIG_THREADS=$t "$ours" verify "$work/dsig-proof-$n-$target.bin" 7
            DSIG_TARGET=$target DSIG_THREADS=1 "$ours" verify "$work/dsig-proof-$n-$target.bin" 7
        done
        "$theirs" prove "$work/signers-$n.bin" "$n" 2 "$reps" "$t" "$work/leanvm-proof-$n.bin"
        "$theirs" verify "$work/leanvm-proof-$n.bin" 7
    done

    echo "== operations of one dsig verification (the gas model's counts)"
    (cd "$here/eth-h2h" && cargo build --release --features opcount --target-dir target-opcount 2>&1 | tail -1)
    for target in qrom128 classical128; do
        DSIG_TARGET=$target DSIG_THREADS=1 "$here/eth-h2h/target-opcount/release/eth-h2h" ops "$work/dsig-proof-$n-$target.bin"
    done

    if [ -z "${SKIP_OFFICIAL:-}" ]; then
        echo "== leanVM's own benchmark"
        if [ ! -d "$work/leanVM/.git" ]; then
            git init -q "$work/leanVM"
            git -C "$work/leanVM" remote add origin https://github.com/leanEthereum/leanVM
        fi
        git -C "$work/leanVM" fetch -q --depth 1 origin "$rev"
        git -C "$work/leanVM" checkout -q FETCH_HEAD
        for t in $threads; do
            (cd "$work/leanVM" && cargo leanvm-bench --prover experimental --threads "$t" aggregate --xmss "$n" --log-inv-rate 2 --repeat "$reps" 2>&1 | grep -v -E '^\s*(Compiling|Downloaded|Downloading|Updating|Locking|Finished|Running)')
        done
    fi
} 2>&1 | tee "$work/eth-h2h-$n.log"
