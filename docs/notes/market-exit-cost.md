# Two payouts, one worker exit

A worker can withdraw two compatible earnings in one existing depth-12 spend. On hbox this cut median proof bytes by 50.0% at Everyday80 and 49.6% at Standard128. The [service example](../../dreggference/crates/dreggference-sdk/examples/service_network/escrow.rs) currently withdraws **different workers'** notes, so both exits there remain necessary. Pairing is an opportunity for a returning worker who owns both notes.

## What scales

The meter counts accepted work. A channel can turn many ticks into one collected worker note. The cost below starts after collection. It excludes funding, inference, claims and buyer refunds. For a single wallet with N available earned notes in one pool, asset and payout destination, immediate one-note exits cost N proofs. Filling both slots brings that to ceil(N/2) if notes are available together. Sum this count separately across eligible groups. Pairing may delay payment and publishes the combined amount. Keep immediate collection available.

The [probe](market-exit-cost.rs) uses the same Lean spend program, witness builder, proof producer and cranked verifier as the [wallet](../../panzk/crates/panzk-passkey-wasm/src/pool5.rs). The program always checks 11,992 words and 12,078 rows. One branch withdraws 4 twice, filling the other slot with a dummy each time. After the first spend it appends the three zero-output commitments and obtains the second path at the changed root. The alternative withdraws 8 using both real inputs from the initial root. Both histories have the same two real nullifiers. They are mutually exclusive.

| Tier | History | Proof bytes | Host crank calls | Prove ms | Verify ms |
| --- | --- | ---: | ---: | ---: | ---: |
| Everyday80 | Two separate | 526,432 | 336 | 992 | 12 |
| Everyday80 | Paired | 263,448 | 168 | 523 | 6 |
| Standard128 | Two separate | 1,153,496 | 667 | 2,313 | 30 |
| Standard128 | Paired | 581,344 | 334 | 1,098 | 15 |

Each column is the median of three trials, summing both singles within each trial first. The 18 proofs all reached PHASE_VERIFIED with the expected key digest, statement root, payout, binding and tier. Proving excludes witness synthesis. Host verification includes parsing the key and constructing the stage. These are local timings with fixture keys, fixed entropy tapes and a fixed order. The probe exercises proof generation and checking only. It does not execute the vault transition, test custody, measure SBF CU or submit transactions.

## Where the bytes go

Representative paired proofs from trial 1, the median by size for both tiers.

| Tier | Prefix through PoW | First leaves | First siblings | Inner siblings | Inner field values | Total |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Everyday80 | 5,656 | 15,600 | 59,392 | 117,184 | 65,616 | 263,448 |
| Standard128 | 9,128 | 39,296 | 131,280 | 240,480 | 161,160 | 581,344 |

The probe tracks the [verifier](../../dsig-v2/crates/dsig-solana-wire/src/slab.rs) proof cursor. Each inner tree supplies four field values per new index, with one already known for every prior index. The remaining inner bytes are sibling digests. It counts once per tree even when no queries coalesce, checks digest alignment and reconciles the total against the consumed proof. Across all nine proofs per tier, sibling hashes alone accounted for 67.1% and 63.9% respectively. Direct stage allocation adds a fixed 645,816 or 1,084,824 bytes per active stage above the proof. Sequential reuse avoids stacking those allocations.

**Next experiment.** Replay three claims into one independently reopened worker wallet. Pair two exits, leave one unpaired and refresh its path after the pair lands. Race a stale single against the pair on two copies of the pool. Check exact vault and recipient deltas, refusal of the losing history, both real nullifiers and the time each payout waited. For wire optimization, measure sibling counts per layer at unchanged tier and query policy before changing a fold schedule.

## Reproduction

Use a scratch directory with the warm dependency directory in DEPS and the std-enabled dsig_solana_wire rlib in SOLANA_WIRE. Set ROOT to the workshop checkout. The hbox run used direct rustc 1.99.1, two codegen units, optimization level 2, the local wire verifier source and warm dreggference_wire with alloc. The uncompressed WPRG SHA256 was `2fbd91596fc93f4e86817ab36bf8f43a64f7bd7e4c75a1221d88093a1f90372d`.

```sh
export DSIG_THREADS=2
gzip -dc "$ROOT/dreggference/crates/dreggference-wire/artifacts/pool5_spend_d12.wprg.gz" > spend.wprg
rustc +1.99.1 --edition=2024 -Copt-level=2 -Ccodegen-units=2 \
  -L dependency="$DEPS" --extern dsig_solana_wire="$SOLANA_WIRE" \
  --extern dreggference_wire="$DEPS/libdreggference_wire-0d91c45e9d8cd667.rlib" \
  -o measure "$ROOT/docs/notes/market-exit-cost.rs"
./measure spend.wprg
```
