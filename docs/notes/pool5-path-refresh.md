# One Pool5 update for every existing wallet at the same checkpoint

Local experiment, 15 December 2026. The [probe](pool5-path-refresh.rs) calls the [shared Pool5 refresh API](../../dreggference/crates/dreggference-wire/src/pool5/refresh.rs) against a [Pool5 account and sparse mirror](../../dreggference/crates/dreggference-wire/src/pool5.rs) with synthetic commitments. The experiment needs no RPC, transactions or service endpoints.

**Question.** A worker keeps a membership path to its funded note and comes back after the pool has advanced. Can the same download update every retained path from that checkpoint, without sending the worker's leaf index to a mirror?

## Result

Yes, for an append-only tree and independently authenticated endpoints. One direct update needs at most 36 sibling hashes at depth 12, independent of the number of new leaves or existing wallets. Each wallet downloads its own copy unless a transport shares it. This saves per-note queries and lets a cache serve identical bytes to unrelated people. A client still reveals which interval it requested.

| Prior leaf count | New count | Shared hash payload | Old paths compared |
|---:|---:|---:|---:|
| 63 | 64 | 96 B | 63 |
| 64 | 128 | 32 B | 64 |
| 65 | 129 | 352 B | 65 |
| 4,096 | 36,864 | 160 B | 4,096 |
| 4,137 | 36,905 | 672 B | 4,137 |
| 7,232 | 40,000 | 384 B | 7,232 |

The two 32,768-append examples would each require 1 MiB for the new commitments alone. A full feed also serves other purposes, including reconstruction by a new mirror. The table prices only the job of refreshing an old path.

The probe compares every account root with an independent sparse representation through 40,000 appends. It compares 25,337 updated paths with full mirror openings, including every old leaf for small intervals. Small cases also cover cross-pool substitutions, equal or reversed intervals, a short publication buffer, missing and extra hashes, wrong commitments, malformed positions, wrong endpoint roots and a one-byte mutation in each transmitted hash. A mutation outside a wallet's branch can leave that wallet's path unchanged. Each transmitted hash mattered to at least one tested wallet in its small interval.

## Why a single message works

Let N be the old count and M the new count. At any height only the parent containing leaf N−1 can include both old leaves and new appends. Its four child intervals are determined by N and height. Publish a child's new hash if it intersects [N, M) and a different child contains an old leaf. If only the first child contains old leaves, omit that child. Otherwise the first child is full and unchanged. At most three hashes qualify per height.

A publisher needs the last old commitment and its opening at M. Walking up that one path gives the four children at each height. A wallet derives the same ordering from the counts. It replaces only sibling entries of matching parents, preserving all other entries. It checks the old path against its saved root and the candidate against the target before replacing anything. The publisher never needs the owned index.

## Use the shared API

1. Obtain each `Snapshot` from a separately authenticated depth-12 Pool5 account with `Snapshot::from_pool`. Retain the scope, count and root together. The host authenticates the program and bank. Equal scope alone cannot decide between forks.
2. A mirror calls `update_len(old, new)` to plan the response. Use `publish` with the commitment at index `old.count - 1` and its opening at `new.count`. The publisher reconstructs the old root by restoring the empty right siblings of that leaf. Send only the occupied prefix of the output buffer. Its capacity can be fixed at `MAX_UPDATE_BYTES` (1,152 bytes).
3. The wallet calls `refresh` with its own index, commitment and old path and the shared bytes. The returned path is valid for that leaf at the pinned target. Persist it and the new snapshot atomically. On any refusal, keep the prior pair. If a wallet has several notes, verify all required paths before advancing their shared checkpoint.

## Cost of serving wallets that missed different intervals

The test uses checkpoints every 64 leaves, starting at 64 and ending at 40,000. The probe prices all 195,000 possible intervals with `update_len`. For each of 624 earlier checkpoints, it generates the direct update to the current tip and advances one retained path. It then exercises both aligned caches on the same paths. All three routes must match the full mirror.

| Publication policy | Total hash bytes | Objects | Median download to latest | Largest download | Max pieces |
|---|---:|---:|---:|---:|---:|
| Direct, every checkpoint pair | 55,480,992 | 195,000 | 320 B | 448 B | 1 |
| Direct, only to current tip | 192,352 | 624 | 320 B | 448 B | 1 |
| Aligned lengths 64 × 2ᵏ | 134,048 | 1,235 | 672 B | 1,088 B | 13 |
| Aligned lengths 64 × 4ᵏ | 87,264 | 826 | 864 B | 1,472 B | 18 |

Each aligned interval starts at a multiple of its length. The client takes the largest aligned step that fits. The cache grows linearly in checkpoint count because each scale has geometrically fewer starts. Direct publication to the current tip regenerates objects whenever the tip advances. Direct generation on demand is also viable with a mirror retaining historical nodes.

Direct updates require only the two pinned endpoints. The aligned routes in this probe require a pin at every intermediate hop. Prefer a direct update where authenticated historical snapshots are scarce or a wallet wakes infrequently. A cache can amortize old intervals across many tips.

The table excludes request and framing overhead, metadata, root authentication, nullifier observations, encrypted deliveries and mirror storage. The probe supplies historical roots from the local run. A deployed client needs trusted scope, count, canonical history and freshness. A cache can withhold data. Batch the requested pieces in one response and measure against a direct on-demand opening. Never treat a cache's supplied root as a host observation.

## Collection and delivery

The ordinary root at count 65 remained recognized until 208 more leaves arrived. The checkpoint at count 64 survived until 4,096 more leaves arrived. That checkpoint cannot cover leaf index 64. Prefer the newest eligible checkpoint containing the funded note, recheck it against the bank before proving, and budget for ongoing appends through consumption. A fresh path lets a wallet prepare a new proof. For an existing proof, a relayer can instead establish that the original root is a prefix of a retained one.

## Recover a spend after eviction

The [SDK](../../dreggference/crates/dreggference-sdk/src/root_refresh.rs) accepts a v1 instruction for a private spend (98), PayWord (102), or JoinSplit (103, including a same-root ordered pair). Call `refresh_spend(&mut instruction, &mirror, old_count)` on the original instruction. For a bilateral RFQ (115), use `refresh_rfq(&mut instruction, &mirror, [Some(old_count), None])` when the first leg needs recovery. Supply a count for either or both legs, in quote order. Two legs sharing one root need only one witness.

The fixed 1,192-byte suffix contains two little-endian u32 counts N and M, the 32-byte commitment at N−1, and the 36 sibling hashes opening it at M. RFQs carry a one-byte mask followed by the selected witnesses in leg order. The verifier derives positions from N−1, hashes the opening against the retained root at M, and hashes the same path with right siblings cleared against the old proof root. The anchor count must still occupy its own slot in the authenticated pool. Neither ring changes as a result of this check. Each successful spend appends its outputs as usual. Regenerate the suffix from a newer mirror if M also ages out. See the [PayWord driver instructions](solana-payword-rpc.md#recover-an-evicted-root).

Keep first delivery separate. A new owner needs the private note, its real position and an initial opening. An old path can be refreshed long after its original root falls out of the program's ring, provided the wallet retained its authenticated checkpoint and the mirror still has the update data. A refreshed membership proof says nothing about whether the note was consumed. [Funding admission](../../dreggference/crates/dreggference-node/src/inference_funding.rs) still has to check deployment, backing and nullifier status.

## Reproduce from a warm workspace

Use a matching current `dreggference-wire` rlib with its default alloc feature. Set `WIRE` to the artifact path from the active build. The probe needs no other crate compilation.

```sh
out=$(mktemp -d)
rustc --edition 2021 -C codegen-units=1 -C opt-level=2 \
  -L "dependency=$(dirname "$WIRE")" --extern "dreggference_wire=$WIRE" \
  docs/notes/pool5-path-refresh.rs -o "$out/probe"
DSIG_THREADS=2 "$out/probe"
```
