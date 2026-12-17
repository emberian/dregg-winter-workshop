# From a retained Agave checkpoint to a later voting table

A fresh Lean Solana client materializes the [captured](../README.md)
slot-30 snapshot and executes blocks 31–65. The snapshot contains two stake
accounts, one vote account and tables for epochs 0 and 1. At slot 32
the executor computes the epoch-2 schedule. The receiver reads that output
from its private replay directory. No RPC rank table enters this path.

| Certified target | Carrier | Policy source | Sole voter weight |
|---|---|---|---:|
| 31 | 32 | Snapshot epoch 0 | 999,999,997,717,120 |
| 32 | 33 | Snapshot epoch 1 | 999,999,997,717,120 |
| 63 | 64 | Snapshot epoch 1 | 999,999,997,717,120 |
| 64 | 65 | Replay at 32, epoch 2 | 1,000,099,995,434,240 |

[epoch-authority](../../../src/bin/epoch-authority.rs) pins the SHA-256 of the complete local snapshot
archive and shred version 19904. This control includes the initial keys,
epoch schedule, account commitment and BlockId. The digest was recorded
from our own stopped ledger and serves only as an independent test input.
[slot30.json](slot30.json) is the compact footer from that ledger's slot
30, opened with the [native footer reader](../../../src/footer.rs). The last FEC
root comes from this opening. The reader requires its BlockId, bank hash
and last tick to agree with the pinned manifest.

[Schedule.lean](Schedule.lean) uses the fork's CertifiedBank.advance on
each carrier. It checks the leader's signed shreds, previous FEC root,
tick, contiguous ancestry and certificate for exactly the preceding
BlockId. The target slot determines the voter table. The host matches
every certified bank to the independent execution log. It checks the
exported epoch-2 row against a private copy of the scheduled bytes and
passes the 35 actual fast aggregates to the [Agave verifier](../quorum/).
The earlier boundary capture supplies four comparisons only after
derivation. The final returned target is 64. Slot 65 is its carrier.

## Evidence and limits

The private hbox run on 16 December 2026 passed all 35 target checks in
both implementations. A fresh Rust extraction from the stopped ledger
reproduced all 36 LSBLOCK1 inputs byte for byte. The Rust host emitted the
same verified result from that input. Target 64 had bank
`220bfc72f31af2d8e7d55c8dc2414567fa6627d2d741e4b5c416b6918ddea570`.
Controls rejected a different snapshot, short output, different bank,
slot substitution, different expected target, stale exported weight,
changed root and BlockId of the predecessor, damaged shreds at 43 and
65, and a wrongly labeled scheduled epoch. Both Lean modules also
typechecked with the reference Lean 4.36.0 toolchain.

The same certificate alone succeeds under the stale weight. One voter
owns the whole denominator either way. The [three-voter control](../quorum/)
separately tests a strict subset under changed weights using local test
keys. We have no captured multi-validator succession joining those two
properties. The archived mainnet tables in research/votor are separate
pins and provide no proof of the intervening transitions.

Only the complete wrapper is the consumer. The schedule executable
assumes trusted replay outputs. Giving it an externally supplied
`stakes-2.bin` discards the derivation. The run assumes the enrolled
key and registration, the client and native verifier, unmodified local
scratch storage, and correctness of this no-warmup 32-slot execution
profile. The delegation is already present at slot 30. No user
transactions occur in the subsequent blocks. Skipped slots, changing
leaders, key rotation, arbitrary feature histories and independent public
consensus bootstrap remain open. This adapter does not authorize a payout.

## Repeat

Use the private Linux fork `~/dev/dregg-lean-solana` at
`6c8c76334774ff12855996a4b761eb8b9c162847` or a copy of its bootstrap,
rt, lib and client directories. Supply the independently held snapshot
and the [offline epoch spool](../../lean-client/README.md) from the
same run. Keep the fixture private. The native executable is the
`votor-epoch-quorum` target of [research/votor](../../votor/Cargo.toml).

```sh
A=$PWD/consensus/research/epoch/authority
export SWARM_MEM_MAX=3G RAYON_NUM_THREADS=2
"$A/build.sh" "$FORK" "$NEW_OUTPUT"
swarm-build cargo build --offline --locked -j2 --manifest-path consensus/Cargo.toml --bin epoch-authority
swarm-build taskset -c 8,9 consensus/target/debug/epoch-authority \
  "$NEW_OUTPUT/checked" "$NEW_OUTPUT/schedule" "$NATIVE" \
  "$SNAPSHOT" "$BLOCKS" --controls
```

The hbox fixture paths are under `/home/hbox/lanes/dww-compare.ee13D0`
in `epoch-snapshot/` and `epoch-blocks/`. To regenerate the blocks use
`lean-replay spool "$CAPTURE" "$NEW_BLOCKS" 30 66` as described in the
[Run10 reproduction](../../lean-client/README.md). The replay directory is
always new and populated only from those bytes. The upstream client
source remains untouched. For the optional reference check from the
output directory, point LEAN_PATH to the fork's compatible built library
oleans plus the current directory and run these commands.

```sh
swarm-build lean +leanprover/lean4:v4.36.0 -j2 -o CertifiedLib.olean CertifiedLib.lean
swarm-build lean +leanprover/lean4:v4.36.0 -j2 Schedule.lean
```
