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
