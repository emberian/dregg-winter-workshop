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

[The control](rollback_control.rs) forced the 4/4 case on this trunk using
known greedy proposals. A late projection error, vocabulary projection error
and invalid verifier logits each restored all layers bit-for-bit on the same
conveyor. The retry accepted all four inputs, emitted the expected bonus and
matched the public eager path after it discarded its checkpoint. The oracle
here is a correctness fixture and does not enter the drafter timings.

These are targeted runs using an isolated Linux node and the compatible warm dependency build. The timing pair preceded the final trace-count guard. With the final guarded model library linked to that instrumented node, the trunk failure, vocabulary failure, invalid logits, and full acceptance controls passed again. The warm dependencies did not build the current full workspace, which also needs newer market and RPC interfaces. The meter replay callers in the current tree explicitly select ordinary or eager behavior.

## Replaying 48 recurrent layers

[The replay](rollback.rs) uses real query, key, value and decay inputs for
all 48 GDN layers. A 16-draw [portable teacher](teacher.rs) run supplied 20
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

## Reproduction

Use an isolated workspace copy on Linux with the usual warm build cache
and resource controls. Set GGUF to the absolute path of the pinned public
Ternary-Bonsai-2.5-27B-PTQ1_0-mtp.gguf file. Raw activations are private.
Run the teacher in a new private directory, only with this fixture.
The first block modifies the isolated node source. Keep this diagnostic
build separate from a service. The harness adds one timer per speculative
GDN row and sums them across layers. Its counter assumes one request.

```sh
set -eu
umask 077
test "$(sha256sum "$GGUF" | cut -d' ' -f1)" = e0fc5f3d47b9c926d52677d303b19df356a2376614b3e1cb9973865fc04ca431
work=$(mktemp -d)
mkdir "$work/raw"
node=dreggference/crates/dreggference-node
python3 scripts/epoch27/rollback_instrument.py "$node"
python3 - <<'PY'
from pathlib import Path
p = Path('dreggference/crates/dreggference-node/src/bonsai_engine.rs')
call = 'cb.step_layer_f32(&q_unit, &k_unit, v_slice, &alpha, &beta)'
s = p.read_text()
assert s.count(call) == 1
p.write_text(s.replace(call, Path('scripts/epoch27/rollback_capture.rs.inc').read_text()))
PY
export RAYON_NUM_THREADS=6 SWARM_MEM_MAX=12G
build=${CARGO_TARGET_DIR:-target}
swarm-build taskset -c 10-15 cargo build -p dreggference-node --lib
for arm in teacher mtp rollback_control
do
    swarm-build taskset -c 10-15 rustc --edition=2021 -O \
        -L "dependency=$build/debug/deps" \
        --extern "dreggference_node=$build/debug/libdreggference_node.rlib" \
        "scripts/epoch27/$arm.rs" -o "$work/$arm"
done
unset ROLLBACK_EAGER ROLLBACK_CAPPED ROLLBACK_CAPTURE
for policy in eager deferred capped
do
    unset ROLLBACK_EAGER ROLLBACK_CAPPED
    if [ "$policy" = eager ]; then export ROLLBACK_EAGER=1; fi
    if [ "$policy" = capped ]; then export ROLLBACK_CAPPED=1; fi
    swarm-build taskset -c 10-15 /usr/bin/time -v "$work/mtp" "$GGUF" 17 4 760,6511,314,9338
done
unset ROLLBACK_CAPPED
swarm-build taskset -c 10-15 "$work/rollback_control" "$GGUF"
(cd "$work/raw" && ROLLBACK_CAPTURE=1 swarm-build taskset -c 10-15 "$work/teacher" "$GGUF" 16)
```

The replay needs only the public bonsai-model API. The measurements used
rustc 1.99.1, CPU cores 10–15, warm dependencies, opt-level 1 for the node
and its model library, and opt-level 3 for the replay and its model library.
The local run used the build host's existing node source and dependency set
with the conveyor change applied. The checks below rebuild the current tree.
The trace consistency guard was added after the timings.

```sh
swarm-build taskset -c 10-15 cargo build --release -p bonsai-model --lib
for variant in run test
do
    flags=
    if [ "$variant" = test ]; then flags=--test; fi
    swarm-build taskset -c 10-15 rustc --edition=2021 -O $flags \
        -L "dependency=$build/release/deps" \
        --extern "bonsai_model=$build/release/libbonsai_model.rlib" \
        scripts/epoch27/rollback.rs -o "$work/$variant"
done
"$work/test"
for args in "clear 4 4" "snapshot 4 3" "defer 4 3" "snapshot 4 4" "defer 4 4" \
    "clear 8 8" "snapshot 8 3" "inverse 8 3" "snapshot 8 8" "inverse 8 8" \
    "inverse 4 0" "inverse 8 4" "inverse 8 7"
do
    swarm-build taskset -c 10-15 "$work/run" "$work/raw" $args
done
swarm-build taskset -c 10-15 cargo test -p bonsai-model --lib -- \
    speculative deferred_terminal same_cursor --test-threads=1
```
