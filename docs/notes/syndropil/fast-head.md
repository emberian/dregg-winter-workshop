# Exact readout of 64 stock Bonsai decisions

The buyer can check the [public coffee answer](../trajectory-replay.json)
with the packed trunk and a packed 248,320-way output matrix. The head
took about 0.17 s for all 64 decisions, including the mandatory
single-row call, down from 1.85–1.88 s on the two final trials. Most of
the running time lies outside both sets of matrix projections.

[Replay harness](../../../scripts/epoch27/trajectory_replay.rs) ·
[Readout](../../../scripts/epoch27/trajectory_head.rs) ·
[Integer kernel](../../../scripts/epoch27/trajectory_replay.packed.rs)

## What is compared

Both evaluations share the pinned Ternary Bonsai 2.5 27B PTQ1_0 model,
use portable ChunkBuf width 8, ColMaxNorm7 weights, 10-bit activations,
and the same zero-temperature decision rule. At replay width 64 there
are 70 input rows. The last claimed ID is checked without feeding it
to the model. Every decision uses all vocabulary entries.

The engine's streamed-head switch routes the normalized and rotated
inputs to a local projection callback. The control calls the original
`apply_col_quant_rows`. The candidate applies the [same packed integer
kernel used for the trunk](../trajectory-replay.md#what-changed) to
the model's own head. In both cases `forward_tokens_verifiable`
computes the last row itself, including its logit digest. The harness
then submits the 63 earlier decision rows through `lm_head_rows`.
Neither call sends anything over a network.

The integer kernel batches up to eight rows per scan. For a remainder
of seven or three we append one zero input **only inside the head**
and discard its scores. Row scaling is independent, and the dummy
row never enters a cache, hash or decision. Thus the earlier 63 rows
take eight scans instead of ten. The head uses 328,775,680 additional
packed bytes alongside the existing 6,287,392,768-byte packed trunk
and original model. It never materializes a full 1.27 GB int8 head.

Each paired pass checked all 64 IDs against the public answer, compared
15,892,480 logit words and 22,937,600 hidden words bit for bit, checked
the activation and final-row logit digests, and required
`state_bit_eq(&state, true)` with zero GDN wraps. This verifies the
local computation on that fixture. It gives no evidence about what an
external provider executed.

## Measurements

Six persistent threads pinned to CPUs 0–5 on a shared Ryzen AI 9 HX
PRO 370. The projection timers include quantization and dequantization.
The last-row time is a subset of head time. Whole time includes state
creation, the prompt, causal recurrence, both projections, greedy checks
and diagnostic capture. It excludes preparation and the final comparison.

| Trial | Head | Head s | Last row s | Trunk projections s | Whole s |
|---|---|---:|---:|---:|---:|
| Pilot | Control | 1.483877 | 0.019508 | 4.007768 | 15.191162 |
| Pilot | Packed, no padding | 0.167143 | 0.007461 | 3.609611 | 13.388346 |
| A | Control | 1.879288 | 0.020090 | 3.768410 | 18.321011 |
| A | Packed | 0.173216 | 0.007902 | 3.930288 | 18.641149 |
| B | Control | 1.854626 | 0.020259 | 3.886746 | 20.523760 |
| B | Packed | 0.167245 | 0.007761 | 3.911954 | 18.926550 |

Each pair ran control first. The pilot used the packed kernel directly
without the extra zero row and overlapped a small test build. The shared
host ran concurrent workloads during A and B. The scan count follows
from the batching schedule. These timings cannot isolate the effect of
the extra zero row. In A the head saved 1.71 s and the rest of the replay
took 2.03 s longer. In B the head saved 1.69 s and the whole replay saved
1.60 s. The head improvement alone cannot predict the change in wall time.

In A the model loaded in 2.118 s, trunk packing took 7.291 s and
head packing took 0.473 s. Peak RSS with both diagnostic traces was
14,218,048 KiB. A separate `--verify-head` process accepted all 64 IDs
in 19.247 s of replay with 0.175 s in the head. It peaked at 13,288,504
KiB and took 32.67 s wall time including loading, both packing steps and
shutdown. Changing only the last ID from 14546 to 14547 failed at
zero-based draw 63. The kernel test also compares lengths 1–15 against
the original evaluator on a synthetic two-block matrix.

## Reproduction

Follow the [replay build and fixture instructions](../trajectory-replay.md#reproduction)
with `trajectory_head.rs` beside the harness. The same binary supports
the original modes. The two new modes read exactly 64 little-endian u32
IDs for the commands below. The first compares two full runs, and the
second checks the answer once without saving diagnostic traces.
The last command is the expected rejection.

```bash
export SWARM_MEM_MAX=18G RAYON_NUM_THREADS=6
"${check[@]}" 64 --check-head 64 < "$private/good"
"${check[@]}" 64 --verify-head 64 < "$private/good"
python3 - "$private/good" <<'PY' | "${check[@]}" 64 --verify-head 64
import pathlib, sys
data = bytearray(pathlib.Path(sys.argv[1]).read_bytes())
data[-4] ^= 1
sys.stdout.buffer.write(data)
PY
```
