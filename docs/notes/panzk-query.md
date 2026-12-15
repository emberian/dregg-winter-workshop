# Fold the consumer's query with the witness

15 December 2026 · PanZK · hbox · baseline `256daefd`

A payment leaf enters `FixedPointChildInput::Leaf` in
[fixed_point_recursion.rs](../../panzk/crates/panzk-zkvm/src/fixed_point_recursion.rs).
[record_zk_child](../../panzk/crates/panzk-zkvm/src/sem_vm.rs) validates
shape and profile, derives placement, taps the bound transcript and calls
`verify_claim_batch_hidden_with_weights`. Both the reduced point and the
weight are consumed. The child proof alone must suffice after its owner
leaves. Passing a prover-supplied weight through that boundary would lose a check.

On the producing side, [ClaimBatch](../../dsig-v2/crates/dsig-slab/src/claim_batch.rs)
already computes the missing value. After the six lane challenges ρ, define

    K(y) = Σ cᵢ laneᵢ(ρ) eq(zᵢ,y)
    M(y) = m(ρ,y)

Every fold specializes the low variable of **both** multilinears. The
last pair is exactly K(r), M(r), including when K vanishes. Use that K
in the hidden residual instead of expanding tiles and walking the points
again. The verifier still derives it independently. GPU completion uses
the existing paired readback and fallback folds both arrays.

Propagate each term's Boolean suffix back to aligned 2,048-word blocks.
Route it once per intersecting block. Empty blocks contribute zero to both
round coefficients. Store only reached K blocks, expand missing ones as
zero on first fold and reuse the allocation for both quarter tables.
Skipping M outside support would change the final opening. In particular
the commitment includes reserved randomness. No division, presumed
nonzero challenge, transcript change, or new commitment is needed.

## Differential

Two-thread CPU release builds under swarm-build. Everyday80 standard
hiding, deterministic test seeds only. Medians of separate processes with
slab tracing, GNU time peak RSS in KiB. Proof length includes framing
and opening, excludes the application successor and public order.

| Book | Runs per version | Full B | Opening B | Batch ms | Prove ms | Decode + verify ms | Peak KiB |
|---|---:|---:|---:|---:|---:|---:|---:|
| Payment pair 17 then 23 | 10 | 148344 | 123072 | 1.394 → 1.037 | 67.85 → 65.55 | 5.91 → 5.90 | 18204 → 18320 |
| Adjacent sumcheck, 8192 honest generated records | 6 | 344976 | 312144 | 189.87 → 157.63 | 1705.61 → 1638.74 | 3.99 → 3.90 | 807100 → 765944 |

The first comparison alternated binaries, the second also reversed order
every other pair. Large-book batch ranges were 186–205 and 153–165 ms.
Full prove ranges overlapped (1653–1784 and 1633–1676 ms). Don't attribute
the entire difference to batching. Both versions rejected reversed orders
or a changed round count. Every wire compared equal with `cmp`.

| Book | Active blocks | Placed words | Cop + batch masks | Width | Slack words | Proof SHA-256 |
|---|---:|---:|---:|---:|---:|---|
| Payment | 2/16 | 2631 | 612+42 | 21 | 6329 | `1ff000f1ada78a2bcdc1e4e037b2ec3146f1176c7d3e6fee2ebc3cebb712a009` |
| Rounds | 921/2048 | 1884184 | 804+56 | 28 | 1251048 | `86860240c57375c1d91cb4338495af16c9918e2440a3e099670d19c9cdc0c927` |

Both native successor descriptors agreed and the verified proofs passed
`check_opening_shape`. These are leaf experiments. They do not measure
another recursive append or induce a smaller q32 guest.

**Estimate.** With N committed words and A reached words rounded to blocks,
the first weight table drops from 40N to 40A bytes. The second case skips
1127 × 2048 × 40 bytes (88.05 MiB) there. Subsequent dense halves, scratch
growth, route lists and the PCS still contribute to measured RSS. Route
storage scales with term/block intersections. Dense queries can lose.

**Lifetime and hiding.** Keep witnesses local through opening and any
general-position retry. The schedule uses claim coordinates and scales,
never word contents. Existing transcript order, commitment, independent
round pads, sparse bank equation and final evaluation remain. No shared
randomness across owners, retained witness service or new serialized
advice. The consumer can decode after dropping execution. Two whole-proof
two-witness view tests passed. This establishes neither joint hiding for
recursive disclosures nor timing resistance. No Vulkan run.

**Next boundary.** One q28 revised trace spent 448 ms committing and
703 ms opening. Keep the original encoding resident through the late
point and bank query where memory permits. Check buffer ownership and
peak cost before proposing additional caching. An independently produced
receipt cannot count on that state. A consumer-selected challenge cannot
move before the commitment or masked messages it authenticates.

## Replay

In two fresh private exports on hbox (baseline and candidate), copy the
same [probe generator](../../scripts/panzk_query.sh) into each and run
from the root. It creates an exclusive test file and uses the checked-in
payment and field fixtures. Keep the output files local.

```sh
SWARM_MEM_MAX=12G swarm-build bash scripts/panzk_query.sh
DSIG_THREADS=2 SWARM_MEM_MAX=12G swarm-build cargo test --offline --locked -j2 \
  -p dsig-slab --lib -- claim_batch whole_uniform_proof_view --test-threads=1
```

Repeat the printed binary (path in `query-path`) with
`DSIG_THREADS=2 RAYON_NUM_THREADS=2 DSIG_SLAB_TRACE=1 QUERY_OUTPUT=trial.bin`
under `swarm-build /usr/bin/time -v` and arguments
`--exact field_probe::rounds --nocapture` or `--exact query_probe --nocapture`.
Compare against the matching baseline .bin. The scoped unit runs here
used rustc at opt-level 1 against the release dependencies.
