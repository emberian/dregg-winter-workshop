# eth-h2h-ref

The reference aggregator (leanEthereum/leanVM at the commit pinned in `Cargo.toml`, experimental
prover, its jemalloc allocator and release profile) on the signer file `eth-h2h signers` writes,
so that it and `dsig-agg` prove the same claims from the same bytes. The verifier runs as its own
process, which is what makes its peak memory measurable.

    RUSTFLAGS="-C target-cpu=native" cargo run --release -- prove signers.bin 1400 2 3 0 ref-proof.bin
    RUSTFLAGS="-C target-cpu=native" cargo run --release -- verify ref-proof.bin 7

`prove FILE N LOG_INV_RATE REPS THREADS OUT`: `THREADS = 0` is leanVM's default (one per physical
core); one warm-up pass is discarded, as in leanVM's benchmark. leanVM's published numbers come
from its own `cargo leanvm-bench`; run that too.

## Counting the verifier's operations

`../leanvm-verifier-opcount.patch` adds counters to leanVM's `verifier` crate (field
multiplications by kind, permutations, hash calls and bytes) and prints them before and after
`verify_execution`. Apply it to an export of the pinned commit and build against that copy:

    git clone https://github.com/leanEthereum/leanVM /tmp/leanVM-src
    git -C /tmp/leanVM-src checkout 17cb5cc6bb9af2321cfff3a50ccbeaf612e0113b
    git -C /tmp/leanVM-src apply "$PWD/../leanvm-verifier-opcount.patch"
    RUSTFLAGS="-C target-cpu=native" cargo build --release --target-dir target-opcount \
        --config 'patch."https://github.com/leanEthereum/leanVM".verifier.path="/tmp/leanVM-src/crates/verifier"'
    target-opcount/release/eth-h2h-ref verify ref-proof.bin 1
    git checkout Cargo.lock    # the patched build rewrites the lockfile's `verifier` entry

The line labelled `verify_execution` of the second pair is one verification; the `before` line
ahead of it is what `AggregateProof::verify` does first (the claim list and bytecode hashing).
