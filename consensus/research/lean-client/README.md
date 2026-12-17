# A second reader for the funded Run10 banks

The local fork in ~/dev/dregg-lean-solana on workshop/certified-bank adds
[CertifiedBank.lean](CertifiedBank.patch) at 635c39d to lean-Solana-client
bd073d9b39385230793f6e53f1e0cce1fe220a56. The patch contains only our
addition. The original checkout remains unchanged.

The [native offline check](../../src/bin/lean-replay.rs) consumes the public data shreds of slots
10–13 from [the actual code-opening run](../../../docs/notes/frozen-bank.md).
It starts with an independently retained local control at slot 9. The
194-byte prior is slot u64 LE, shred version u16 LE, BlockId, last tick,
last FEC root, leader key (32 bytes each), compressed BLS key (48), and
stake u64 LE. [Extraction](../../src/bin/lean_replay/capture.rs) uses
the stopped local ledger, its producer log and the rank table recorded
for this run. The receiver embeds the original pin and requires byte
equality even when checking a separately extracted capture.

The fork checks leader signatures, shred and entry consistency, parent
links, the proof of history and the following footer's finality certificate
for each target. Output is three lines of slot, BlockId, bank hash and last
tick. Slot 13 carries the final certificate for 12 and is never emitted
as a certified tip. The Rust host requires the complete three-line result
and compares the endpoints against native Agave evidence. It uses the
receiver's requests and [native bank reader](../../src/bank.rs) to check
deployment, account transitions and recovered fill and expiry records
against the actual EVM inputs. It prints the verified tips and roots as
one JSON object only after all comparisons and controls pass.

On hbox all three tips agreed. Both expiry answers came from slot 12,
the paid fill from slot 10. We also checked the intermediate frozen bank
at 11 against the original and replayed logs. Changed predecessor ID,
tick, FEC root, leader, BLS key, damaged carrier and lost carrier all
failed without a partial result.

This adapter checks the committed bank hash. It does not run the Lean
transaction executor or independently calculate the stake snapshot.
It assumes the enrolled local leader and sole voter, consecutive slots,
a single epoch and the valid-block rules of the captured fork. The
earlier [four-boundary test](../epoch/README.md) explains why an accepted
certificate cannot establish the correct stake weights.

## Reproduce

Use an isolated Linux x86-64 fork of that revision. Apply CertifiedBank.patch
at the source root if starting from upstream. On hbox use two cores
and a private build directory. From the fork root run

```sh
mkdir -p build
SWARM_MEM_MAX=4G swarm-build taskset -c 4,5 bootstrap/leanc --whole --proven "" --kernel "" -I rt -I lib -o build/certified client/CertifiedBank.lean
```

With the [frozen-cert binary](../../agave/Cargo.toml) built, run from the
workshop root. Set FORK to the absolute checkout path and FROZEN_CERT
to the native verifier. The checked-in capture needs no ledger database.

```sh
swarm-build cargo build --locked --offline -j2 --manifest-path consensus/Cargo.toml --bin lean-replay
REPLAY=$PWD/consensus/target/debug/lean-replay
SWARM_MEM_MAX=4G swarm-build taskset -c 4,5 "$REPLAY" check "$FORK/build/certified" "$FROZEN_CERT"
```

To collect again from a stopped Run10 ledger, set CAPTURE to the run
directory containing `ledger/`, `ranks.json` and `anchor.json`.
The [secondary reader](../votor/src/bin/replay_vectors/shreds.rs) uses a
local RocksDB `ldb` command selected via LDB or PATH. The destination
must be new. On Linux the collector stages in the destination parent
before installing the complete set. This is a fixture exporter and
does not guarantee crash durability.

```sh
swarm-build "$REPLAY" extract "$CAPTURE" "$NEW_CAPTURE"
swarm-build "$REPLAY" check "$FORK/build/certified" "$FROZEN_CERT" "$NEW_CAPTURE"
```

## Independent transaction replay

The fork now executes both ledgers from Agave snapshots. This is separate
from the three-line certified block handoff above. The independently
computed hashes and the signed blocks agree, with the same local genesis
and snapshot trust. No live validators or public funds were involved.

* Run10 snapshot at 3 verified 352 live accounts, the full 2048-byte
  lattice vector and the snapshot checksum. Offline replay executes
  slots 4–13, including the failed transaction, actual SBF fill and
  code and marker credits. The original client agreed through slot 12.
  Slot 13 differed only in vote account data. The 300 ms genesis slot
  duration meant a vote timestamp remained unchanged. Fixed 200 ms
  advanced it by a second. Both JIT and interpreter matched 10/10 after
  the timing correction.
* The [epoch ledger](../epoch/README.md) snapshot at 30 contains the
  earlier delegation. Replay 31–66 includes no user transactions but
  crosses both reward boundaries. Stock replay first differs at slot
  32. The fork's integer schedule matches 36/36 with budgets 8161005114
  and 8161004652. Tests compare fixed-supply vectors against Agave
  4.5.0 math-utils/src/inflation.rs compiled directly with rustc.
  The supported integer profile is full inflation and accelerated taper
  from genesis, no warmup, with the tested slot regimes. This does not
  establish arbitrary activation histories or multi-validator authority.

The same Rust collector writes LSBLOCK1 from the stopped private ledgers.
Use the same private host and resource settings as the
[original bank run](../../../docs/notes/frozen-bank.md).
COPY below is a private copy of genesis.bin, genesis.tar.bz2 and rocksdb
from the stopped ledger. No validator identity files are needed. Use a
new scratch directory for each run. For the epoch ledger change 3 and
13 to 30 and 66, and use count 36. Select the expected snapshot hash
independently for real use.

```sh
swarm-build agave-ledger-tool -l "$COPY" create-snapshot 3 snapshot
swarm-build "$CLIENT" snapshot --file snapshot/*.zst --accounts state --workers 2
swarm-build "$REPLAY" spool "$CAPTURE" blocks 3 13
swarm-build "$CLIENT" replay --state state --blocks blocks --count 10 --signatures 1 --require-match
```

On hbox, native collection reproduced the original Run10 pin and all
46 saved blocks across the two ledgers byte for byte. Both freshly
extracted and checked-in shreds passed the three-tip check, including all
seven refusals. The client matched the ten Run10 banks and checked five
transaction signatures. Asking for an interval past the final available
block failed without leaving a partial output directory.

Local hbox paths are ~/lanes/dww-compare.ee13D0 for the binaries and
scratch stores, ~/lanes/dww-e-812/run10 and ~/lanes/dww-epoch.Yqo2HQyg/v1
for the private source runs. The local fork is ~/dev/dregg-lean-solana,
branch workshop/certified-bank. Keep the binary fixture, vote timing,
integer budget and CLI verdict changes distinguishable in comparisons.

Upstream reports are [vote timestamps](https://github.com/Lean-Client/lean-Solana-client/issues/9),
[offline status](https://github.com/Lean-Client/lean-Solana-client/issues/10)
and [inflation](https://github.com/Lean-Client/lean-Solana-client/issues/11).
The offline flag checks replay agreement. Independently verify the
certifying successor and its target before treating any result as final.

Lean Audit Kit on official Lean 4.36.0 IR marked nested paths in
Alpenglow and Block. For the 655-voter epoch-1100 fixture the median
of seven native runs was 4.26 ms to rank and 54.61 ms for signer
construction including ranking. Replay caches the ordering. An IR path
alone does not establish a per-block bottleneck in the custom compiler.

Two scoped reviews of the timing arithmetic prompted the warmup,
overlap, saturation and crossing controls. The gate keys are mapped
to effective slots by voteSchedule, including activation at slot zero.
The effective slot is positive. The arithmetic helper requires shortest
duration first, as supplied by the fixed gate table.
