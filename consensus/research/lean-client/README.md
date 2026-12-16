# A second reader for the funded Run10 banks

The local fork in ~/dev/dregg-lean-solana on workshop/certified-bank adds
[CertifiedBank.lean](CertifiedBank.patch) at 635c39d to lean-Solana-client
bd073d9b39385230793f6e53f1e0cce1fe220a56. The patch contains only our
addition. The original checkout remains unchanged.

The [offline check](check.py) consumes the public data shreds of slots
10–13 from [the actual code-opening run](../../../docs/notes/frozen-bank.md).
It starts with an independently retained local control at slot 9. The
194-byte prior is slot u64 LE, shred version u16 LE, BlockId, last tick,
last FEC root, leader key (32 bytes each), compressed BLS key (48), and
stake u64 LE. [Extraction](extract.py) used the stopped local ledger,
its producer log and the rank table recorded for this run. Protect this
pin separately from sender evidence.

The fork checks leader signatures, shred and entry consistency, parent
links, the proof of history and the following footer's finality certificate
for each target. Output is three lines of slot, BlockId, bank hash and last
tick. Slot 13 carries the final certificate for 12 and is never emitted
as a certified tip. Python requires the complete three-line result and
compares the endpoints against native Agave evidence. It uses the
independent receiver requests to check deployment, account transitions
and recovered fill and expiry records against the actual EVM inputs.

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

With the [Agave prerequisites](../../agave/requirements.txt) and the
frozen-cert binary built, run from consensus/agave, setting FORK to
the absolute checkout path.

```sh
SWARM_MEM_MAX=4G swarm-build taskset -c 4,5 env/bin/python -B ../research/lean-client/check.py "$FORK/build/certified"
```
