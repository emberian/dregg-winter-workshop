# Reusing approved Solana code in a bank opening

The [Run10 capture](../../agave/code-opening.json.gz) contains a credit
to a fill marker and a later bank with credits to two expiry markers.
Both banks include the executable Program and its ProgramData account.
Each ProgramData image contains the same 45 bytes of loader metadata
and 2,382,344 bytes of ELF. The lamport balances differ.

The [transport](../../src/deployment.rs) keeps the metadata, digest of
the complete account data, keys, balances, owners and executable flags.
A receiver with the approved ELF can restore its bytes locally. This
reduces transmission costs while retaining every old and new image in
the signed bank difference. The same BLAKE3 XOF work remains.

The [receiver](../../src/bank.rs) uses independently enrolled deployment,
validator and funded order policy. The [fixture pins](pins.json) are
a snapshot for replay. Their approved ELF SHA-256 is
`e0f8bb2d89821817af666383010c83ead568d98c122da30b55f142760d374f5d`.
On a first read, use full transport or obtain a matching local executable.
This experiment inherits the [genesis-only loader policy, single-validator
trust and signed-difference assumption](../../../docs/notes/frozen-bank.md).

## Cold replay

From the consensus directory, build the certificate verifier and CLI
on hbox. The CLI uses `agave/target/debug/frozen-cert` by default.
Set `FROZEN_CERT` to the path of your own trusted build if needed.

```sh
swarm-build cargo build --manifest-path agave/Cargo.toml --locked -j2
swarm-build cargo build --release --locked -j2 --bin bank-replay
B=target/release/bank-replay
A=agave/code-opening.json.gz
P=research/deployment/pins.json
D=$(mktemp -d)
swarm-build "$B" test
swarm-build "$B" pack "$A" "$D/full.gz" --full
swarm-build "$B" receive "$D/full.gz" "$P" --full
swarm-build "$B" pack "$A" "$D/compact.gz"
swarm-build "$B" receive "$D/compact.gz" "$P" approved.so
swarm-build "$B" pack "$A" "$D/history.gz" --history
swarm-build "$B" receive "$D/history.gz" "$P" approved.so --history
```

Each receive command emits the same JSON object holding three hex-encoded
197-byte EVM inputs. Both expiry requests share one authenticated bank.
History mode authenticates only the later bank's certificate and opens
the older bank via the later bank's SlotHashes. It requires a corresponding
entry in that authenticated window. The older bank still needs its full
account changes, vector opening, execution clock and last tick.

The [test command](../../src/bin/bank_replay/controls.rs) can take an
independent ELF path. With no argument, it provisions the fixture ELF
from the archive solely for the regression. The receive command never
uses that fallback. Tests check all three EVM inputs and singleton roots,
swapped request order, atomic rejection of mixed batches, wrong ELF,
missing code, injected anchor, altered metadata, missing row, missing
blob and changed balance. Recomputing all references after altering
loader metadata passes blob integrity but fails the certified bank.
The same command also checks the separate Run7 deployment-history
control and the recorded second boundary during a fill.

## hbox measurements

| Run10 packet | Compressed bytes | Warm native receiver |
|---|---:|---:|
| Full account data | 1,052,154 | 25.9 ms |
| Approved ELF held locally | 19,253 | 18.2 ms |
| Approved ELF and SlotHashes | 17,699 | 15.9 ms |

One warm sample per mode from the release Rust CLI with the debug
certificate verifier and two CPUs. Timing includes decompression,
reconstruction and authentication of all three records. It excludes
packing, disk reads of the packet and policy, and provisioning the ELF.
The original gzip of 1,042,144 bytes used a different compressor and
included test-only fields. Use the table's common encoder for comparisons.
The separate receiver commands also reproduced byte-identical output
between modes and refused incompatible mode flags and wrong policy.

## From a stopped capture

With Agave 4.5.0's `agave-ledger-tool` on PATH and RocksDB's `ldb` on PATH
or selected by `LDB`, run from the consensus directory. The capture
directory contains `policy.json`, `ranks.json` and a stopped `ledger`.
Supply the approved program independently. The output must be new.

```sh
swarm-build cargo build --release --locked -j2 --bin bank-export
D=$(mktemp -d)
swarm-build target/release/bank-export "$CAPTURE" approved.so "$D/export"
swarm-build target/release/bank-export "$UPGRADE_CAPTURE" approved.so "$D/diagnostic" --upgrade replacement.so
```

The exporter copies only genesis and RocksDB data into scratch, reads
the public freeze and finality log, and replays full accounts including
sysvars from genesis at each target slot. It compares the live and
replayed freezes, checks full-state and net-change arithmetic, opens
the linked shreds and checks native fast certificates. Output files
describe this captured run. Enrollment remains a separate decision.
On hbox, Run10 regenerated the same seven JSON values after sorting
object keys. The upgrade control verifies the original binary before
the upgrade and the replacement afterward. It confirms that the old
marker still opens after a credit while the deployment policy fails.
Diagnostic mode emits no settlement files or anchor.
