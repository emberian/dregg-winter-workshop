# Which epoch signed the block?

The [Lean reader](Quorum.lean) consumes the same three voter registrations,
weights, compressed signatures and signer bitmaps as the [Agave
fixture](../quorum/fixture.json). The fixture uses generated local votes.
No validator ledger, leader shreds or transaction execution are involved.
The cluster has 32 slots per epoch with no warmup.

| Target slot | Carrier slot | Signed stake if forced to epoch 1 | Signed stake if forced to epoch 2 | Target verdict |
|---|---|---:|---:|---|
| 63 | 64 | 80/100 | 79/100 | accept |
| 64 | 65 | 80/100 | 79/100 | reject |

Each row uses one fixed aggregate by the same first two keys. Both
signatures verify, even in the 79% case. All three keys together pass
for both targets. The eight trials cover both targets, both signer
subsets and both forced tables.

The [Rust driver](../../votor/src/bin/check-epoch.rs) writes non-ranked 160-byte epoch stake records
using deterministic, distinct node labels and the vote addresses supplied
by the generator. It frames the aggregates as fast finality certificates
with no rewards. The reader checks the vote-account-bound possession
proofs with Alpenglow.possessed, parses the table files and footer data,
and calls RunReplay.signersFor on the carrier and then the target.
Alpenglow.signedStake and finalProven independently provide the verified
weight and verdict. An additional check requires the requested slot and
block ID to match. Separate files model receiver inputs in this test.
The driver itself knows both sides of the fixture.

## What could change an answer

* Forced carrier selection rejects the valid slot 63 aggregate. A cold
  reader without either table rejects all eight trials.
* An artificial second branch swaps the tables while keeping epoch numbers
  and keys. Passing that branch's nonempty cache for the **same epoch**
  to signersFor flips both two-voter decisions. Rebuilding from the chosen
  branch restores both. A caller crossing histories must clear this cache
  or bind it to a branch and table commitment. This control deliberately
  transfers a cache between manifests. It does not show that the fork's
  normal replay loop does that.
* At weights 60/20/20 the compressed keys order the tied voters. The same
  aggregate needs a bitmap naming ranks 0 and 2 instead of 0 and 1.
  Neither raw file order nor weight alone suffices.
* Both implementations reject swapped possession proofs, swapped vote
  addresses, a changed block, slot or shred version, and a valid aggregate
  offered against a different requested slot or block.

## Repeat

From the workshop root on x86-64 Linux, set FORK to a read-only checkout
of dregg-lean-solana at 6c8c76334774ff12855996a4b761eb8b9c162847.
Use a private Cargo target and the local Agave dependencies.

```sh
export SWARM_MEM_MAX=3G CARGO_BUILD_JOBS=2 RAYON_NUM_THREADS=2
export CARGO_TARGET_DIR=$(mktemp -d)
swarm-build cargo build -j2 --locked --offline --manifest-path consensus/research/votor/Cargo.toml \
    --bin votor-epoch-quorum --bin check-epoch
bin=$CARGO_TARGET_DIR/debug
swarm-build "$bin/check-epoch" --native "$bin/votor-epoch-quorum" --fork "$FORK"
```

The driver regenerates the fixture and checks byte equality before
replay. When moving the binary between checkouts, pass `--epoch-dir DIR`
to select the local directory containing boundary.json, lean/ and
quorum/. Omitting `--fork` runs the native controls alone.

[Captured.lean](Captured.lean) independently checks the four archived
single-voter certificates. At each slot it compares the real weight,
weight one, shifted slot, changed block and wrong network. The native
CLI refuses the wrong network at enrollment. To also check that
mutation against a previously enrolled key, add
`--frozen-cert consensus/agave/target/debug/frozen-cert` to run all
20 comparisons against the original verifier as well.

Both Lean programs compiled with the fork's whole-program kernel and
proven flags. On hbox the full differential including frozen-cert passed
in about 3.4 seconds including Lean compilation and excluding the Rust
build. Official Lean 4.36.0 also type-checked both Lean sources against
the fork's built modules.

These checks establish agreement for the tested decisions. Both readers
still need a trusted schedule, a selected chain and an authenticated
source for the epoch stake tables. The label on a table and the votes
checked using that table cannot supply this provenance.
