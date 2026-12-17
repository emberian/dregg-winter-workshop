# When to write a speculative GDN chunk

A ChunkBuf readout is complete before its chunk is folded into the base matrix.
If the last candidate of a speculative round fills the chunk, the verifier can
decide before that write. Rejection truncates buffered updates and replays the
accepted decays. Full acceptance folds the chunk once. A later read still
requires a materialized matrix, so a boundary inside a round retains the eager
snapshot. Only the conveyor's immediate target decision uses this policy.
Prefill, independent draft heads, public speculative calls and transcript
replay keep their existing behavior. A token cursor alone cannot distinguish
the two policies. Resolution also checks the flush count and buffered length.

## Local 27B decoding

One paired CPU run on persvati used the same instrumented binary, all 64
trunk layers, the real blk.64 drafter, greedy decoding, ColMaxNorm7 with 10-bit
activations, T = 4, W = 8, and 17 draws from prompt 760,6511,314,9338. R = 8
is the accounting bucket. The projections ran locally. These measurements
exclude encryption, transport and verification of remote work. The comparison
uses the sum of reported step times including prefill, excluding model loading.

| Policy | Greedy s | MTP s | MTP / greedy | Accepted drafts | Rounds | Peak RSS KiB |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Eager | 16.839 | 24.518 | 1.456 | 9/20 | 7 | 7,349,396 |
| Deferred | 16.758 | 23.666 | 1.412 | 9/20 | 7 | 7,345,632 |
| Deferred, capped at boundary | 16.867 | 25.287 | 1.499 | 7/20 | 9 | 6,745,108 |

All three runs matched the 17 greedy tokens and every final logit bit. Two of
seven uncapped target rounds ended exactly at a flush. The first began at position 4
and accepted 1/4. The second began at 12 and accepted 2/4. Together those
rounds took 6.730 s eager and 5.796 s deferred. Timed GDN steps plus
checkpoint resolution within them took 1.203 s and 0.256 s respectively.
The other rounds included three internal crossings at positions 5, 7 and
14, so the process still needed full snapshots. The total time reduction of
3.5% in one pair is workload dependent.

Capping at the next boundary was an isolated third run. It used widths
4, 3, 1, 4, 4, 4, 2, 4 and 3. Peak RSS fell 586 MiB relative to uncapped
deferral. Total GDN plus resolution time over target rounds fell from
2.453 to 1.965 s. Two extra rounds raised overall latency by 6.85% and
increased the local-draft projection count from 2,048 to 2,560. The
production conveyor leaves width selection alone.

The control forced the 4/4 case on this trunk using
known greedy proposals. A late projection error, vocabulary projection error
and invalid verifier logits each restored all layers bit-for-bit on the same
conveyor. The retry accepted all four inputs, emitted the expected bonus and
matched the public eager path after it discarded its checkpoint. The oracle
here is a correctness fixture and does not enter the drafter timings.

These are targeted runs using an isolated Linux node and the compatible warm dependency build. The timing pair preceded the final trace-count guard. With the final guarded model library linked to that instrumented node, the trunk failure, vocabulary failure, invalid logits, and full acceptance controls passed again. The warm dependencies did not build the current full workspace, which also needs newer market and RPC interfaces. The meter replay callers in the current tree explicitly select ordinary or eager behavior.

## Replaying 48 recurrent layers

The replay used real query, key, value and decay inputs for
all 48 GDN layers. A 16-draw portable teacher run supplied 20
processed positions, including five prompt tokens. The teacher also matched
3,973,120 logit values under independent teacher forcing. Each process first
executes 12 positions. Its timed region handles the next four or eight rows
across the second flush, then resolves the specified prefix. Peak RSS is
sampled before rebuilding all reference states. Equality includes cache
contents, residuals, decay anchors, wraps, peak bits and cursors.

| Rows → accepted | Method | Total ms | Resolve ms | Retained bytes | Peak RSS KiB |
| --- | --- | ---: | ---: | ---: | ---: |
| 4 → 3 | Snapshot | 553.0 | 0.5 | 626,982,528 | 1,245,788 |
| 4 → 3 | Deferred | 120.5 | 0.3 | 171,264 | 657,812 |
| 4 → 4 | Snapshot | 553.3 | 1.2 | 626,982,528 | 1,245,676 |
| 4 → 4 | Deferred | 438.5 | 317.4 | 171,264 | 657,760 |
| 8 → 8 | Ordinary sequential | 546.0 | 0.0 | 0 | 645,280 |
| 8 → 8 | Snapshot | 853.2 | 1.1 | 627,063,168 | 1,258,116 |
| 8 → 8 | Packed inverse | 588.4 | 1.2 | 60,278,336 | 704,412 |
| 8 → 3 | Snapshot | 664.5 | 1.3 | 627,063,168 | 1,258,140 |
| 8 → 3 | Packed inverse | 932.8 | 346.4 | 60,278,336 | 704,432 |

Each line is one trial. Retention counts actual vector capacities and outer
metadata immediately before resolution. It excludes allocator overhead and
the live state, including its still-pending updates. Process RSS includes
both. All trials matched independent sequential replay, including additional
inverse cases accepting 0, 4 and 7 rows. Snapshot timing varied even when
the measured forward work was identical. Prefer the allocation and undo
counts when weighing the tradeoff.

The packed inverse remains an experiment. Write S = 2^20 and
x = S·m + residual before the flush. For positive integer decay g ≤ S,
the post-flush state minus the known update is y = floor((g·x + S/2)/S).
The preimage is a consecutive integer interval of length at most ceil(S/g).
Saving the low b = 20 − floor(log2(g)) bits of x therefore identifies x.
Those bits come from the residual. The benchmark bit-packs 15,835,136 bytes
of tags and retains the full prior matrix and residual on 69 of 2,304 heads
where g = 0. It also retains the complete key and delta updates, decays,
anchors and counters needed for an exact undo. The code checks the numerical
bounds used by its fast quotient and update summation. It covers exact
decayed error feedback, no wrapping and one second-chunk crossing. An
inverse undo costs hundreds of milliseconds on a rejected crossing.
Deferring the final write avoids that work entirely for an aligned batch.

## Checks

The deferred terminal write is `ChunkBufClear`'s speculative API in
[bonsai-model](../../hfhss/crates/bonsai-model/src/lib.rs). Its unit tests
compare deferred and eager resolution at every accepted prefix and reject a
resolution whose flush policy differs at the same cursor:

```sh
cargo test --locked -p bonsai-model --lib -- speculative deferred_terminal same_cursor
```
