# eth-h2h

leanXMSS aggregation with `dsig-agg`, over signatures made by the reference implementation
(`lean_xmss` of leanEthereum/leanVM, pinned in `Cargo.toml`). The signers are the ones leanVM's
own benchmark aggregates (`cargo leanvm-bench aggregate --xmss N`): 32 keys, signer `i` key
`i % 32` signing round `i / 32`'s message, so both systems prove the same claim list.

    cargo run --release -- signers 1400 signers.bin     # sign (slow: 32 full keys), cross-check
    cargo run --release -- prove signers.bin 1400 3 proof.bin
    cargo run --release -- verify proof.bin 7
    cargo run --release -- differential signers.bin 2000
    cargo run --release --features opcount -- ops proof.bin   # the verifier's operation counts

`DSIG_THREADS` sets the worker threads, and `DSIG_TARGET=classical128` the soundness target of
the opening (default `qrom128`). `verify` is its own process so that its peak memory can
be measured from outside (`/usr/bin/time -v`); on Linux each command also prints its own peak
resident set. Results and the comparison are in `notes/ethereum-pq-aggregation.md`.
