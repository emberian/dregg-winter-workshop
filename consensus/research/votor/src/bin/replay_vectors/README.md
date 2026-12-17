# Replaying archived Votor evidence

Run from the workshop root on Linux with a private target directory. The
[driver](../replay-vectors.rs) checks the SHA-256 of a local
[solana-thin 0.2.0 archive](https://static.crates.io/crates/solana-thin/solana-thin-0.2.0.crate)
before reading five public fixtures with tar. It calls the sibling
votor-certificate-replay executable and passes the certified BlockId to
[the shared footer verifier](../../../../../src/footer.rs). The archive is
required only for the first replay. No network fetches occur.

```sh
export SWARM_MEM_MAX=8G RAYON_NUM_THREADS=2 SOLANA_RAYON_THREADS=2
export CARGO_TARGET_DIR=$(mktemp -d)
swarm-build cargo build --locked --offline -j2 --manifest-path consensus/research/votor/Cargo.toml --bins
swarm-build cargo build --locked --offline -j2 --manifest-path consensus/agave/Cargo.toml --bin frozen-cert
B=$CARGO_TARGET_DIR/debug
swarm-build "$B/replay-vectors" archive "$ARCHIVE"
swarm-build "$B/replay-vectors" boundary consensus/research/epoch/boundary.json "$B/frozen-cert"
swarm-build cargo test --locked --offline -j2 --manifest-path consensus/research/votor/Cargo.toml --all-targets
```

The archive gate reproduced 13 synthetic verdicts, nine historical
certificates and the bank opening at slot 473100911. The [32-slot
epoch test](../../../../epoch/README.md) independently checks positive
and negative signature controls at 31, 32, 63 and 64, including the
one-lamport sole-voter control. Both use receiver-trusted historical
rankings and assume key registration. A valid certificate under the
only signer's key cannot authenticate the weight of that signer.
See [the Lean differential](../../../../epoch/lean/README.md) for a separate
implementation and the weight-sensitive three-key test.

## Local regeneration

Use Agave 4.5.0 CLI binaries, GNU timeout, curl and ldb. Override
the ldb path with LDB if needed. The observer starts a disposable
test validator on loopback ports 28421–28423 and 28500–28600.
Keep the scratch folder and all local test keys private. Run in a new
directory with the clock, stake activation and contiguous-slot assumptions
of this fixture.

```sh
D=$(mktemp -d)
gcc -shared -fPIC consensus/agave/loopback.c -ldl -o "$D/loopback.so"
swarm-build "$B/replay-vectors" observe "$D/v1" "$D/loopback.so"
swarm-build agave-ledger-tool -l "$D/v1/ledger" accounts --no-snapshot --halt-at-slot 31 --output json > "$D/v1/31.json"
swarm-build agave-ledger-tool -l "$D/v1/ledger" accounts --no-snapshot --halt-at-slot 66 --output json > "$D/v1/accounts.json" 2> "$D/v1/replay.log"
swarm-build "$B/replay-vectors" extract "$D/v1" "$B/frozen-cert"
```

The [reader](shreds.rs) opens a private RocksDB secondary and requires
complete consecutive 32-shred groups. Each target and carrier opening
must match the producer and replay observations. An existing boundary.json
is never overwritten. The native extraction reproduced the earlier public
fixture exactly after JSON decoding. A fresh private hbox capture sampled
slots 3, 35 and 67 with the same epoch weights and four newly signed banks.
No deployment or public chain access is involved.
