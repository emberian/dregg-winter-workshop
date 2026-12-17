# Finding one crossed cache in a 27B execution

Twelve field moments recovered all six invalid local transitions at
**layer 37, positions 10 through 15**. The decoder also recovered
their six projected values exactly. Eight moments yielded no sparse
solution on this trace. Both honest histories gave the empty set. The
full cache substitution was too dense for either budget.

[Measured results](frequency-live.json) ·
[Original cache experiment](../trajectory.md#one-wrong-state-five-more-right-tokens) ·
[Rust measurement](../../../scripts/epoch27/locator_live.rs) ·
[Driver](../../../scripts/epoch27/locator_live.py) ·
[Decoder](../../../scripts/epoch27/trajectory_locator.py)

| Supplied history | Binary32 words wrong locally | Faulty rows | 8 moments, s = 4 | 12 moments, s = 6 |
|---|---:|---:|---|---|
| A followed by A | 0 | 0 | Empty | Empty |
| B followed by B | 0 | 0 | Empty | Empty |
| A followed by B | 1,966,079 | 384 | No solution | No solution |
| A with only layer 37's cache from B | 30,720 | 6 | No solution | Six recovered |

## What the moments measure

The original audit fixes 65 ordered two-part boundary streams, from
embedding to final hidden output. For each case the instrumented audit
hashes the prompt-side IDs, ordered answer and those 65 digests,
flushes the result, then samples 10,240 independent uniform M31
coordinates from OS randomness by rejection. The same vector is used
for all layers and rows of this case.

Each layer replays its **own supplied inputs** from position zero,
checks its ten prefix rows bitwise and predicts six continuation rows.
Each binary32 word is split into two unsigned 16-bit limbs. Subtract
the claimed limbs from the predicted limbs and dot the resulting
10,240 signed differences with that vector modulo p = 2³¹ − 1. Each
nonzero limb difference stays nonzero in the field. A fixed nonzero
row can still project to zero with probability 1/p. Reusing the same
vector makes misses correlated. Every faulty row survived in both runs.

This distinction matters because 27 successive layers emitted different
values in the single-cache case. The last 26 processed their changed
inputs correctly. No answer ID changed. Comparing each layer to its
own transition identified the one bad handoff.

For row t and layer l let e[t,l] be the measured scalar. The prefix
checks justify zeros at t < 10. Write

    F(X) = Σ e[t,l] X^(t + 16l)
    m[k] = F(7^k)  for 0 ≤ k < 2s.

The [Prony decoder](../trajectory-locator.md) receives the first 2s
moments and a public dictionary of 1,024 distinct nodes. It receives
neither the error locations nor their amplitudes as inputs. The
driver checks the known fixture locations **after** decoding. A
failed decode gives no acceptance and no indication of which layers
are clean.

## Why use a fresh point?

A forged alternative added 13 nonzero suffix terms in layers 0–2
whose first twelve moments all vanish. This changes the six-entry
reconstruction to a 19-entry table with **the same twelve moments**.
The driver sent the decoded candidates and this alternative back to
the Rust child. Only then did the child draw a fresh uniform field
point z. It compared their evaluations at z with F(z) computed by
Horner's rule from the full local array. It separately checked every
coefficient for exact equality. Both checks distinguished the
alternative from the recovered six-entry table. The same control
on each honest trace also failed validation.

A fixed different scalar table passes this point test with probability
at most 1023/p, since the nonzero difference polynomial has degree at
most 1023. This is conditional on the fixed projected table. It does
not cover an earlier channel cancellation. A remote verifier would
still need a binding to the request and release, the layer transitions
and a way to authenticate both the moments and the fresh evaluation.
This is a local diagnostic with access to the full streams.

## Cost and reproduction

Two runs on six pinned CPU cores agreed on all four digests and fault
locations. In the second, local replay of all 64 layers on the single
cross took 4.046 s, including boundary hashing. Projection took
3.130 ms, forming twelve moments 36 μs, Python decoding for s = 6
1.98 ms and validation 19.5 μs. The last figure covers the full and
three candidate evaluations and direct comparisons, excluding IPC and
randomness. Twelve M31 elements fit in 48 bytes with u32 encoding.
This is the size of a locator input. Computing it here required
all-layer replay. The four-case process including model loading,
packing, trace construction and controls took 43.30 s.

Use the library bindings and pinned GGUF from the
[history build](../trajectory.md#reproduce-the-history-check).
The preparer checks the source hash of the seam audit and adds the
hooks to a fresh private copy. The normal replay modes stay unchanged.
The driver reports aggregates without storing activations or amplitudes.

```bash
export SWARM_MEM_MAX=19G RAYON_NUM_THREADS=6
driver=scripts/epoch27/locator_live.py
python3 -B "$driver" --prepare "$private/live"
swarm-build taskset -c 6-11 rustc +1.99.1 -O -C strip=debuginfo --edition=2021 \
  --cfg history -L dependency="$deps" -L dependency="$(dirname "$node")" \
  --extern dreggference_node="$node" --extern bonsai_model="$bonsai" \
  --extern dark_3pc_core="$core" --extern blake3="$blake" \
  "$private/live/trajectory_replay.rs" -o "$private/live-run"
swarm-build taskset -c 6-11 python3 -B "$driver" \
  --executable "$private/live-run" --model "$model"
```
