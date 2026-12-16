# Which direction does ChunkBuf forget?

**A saved projection along the new key does not recover a zero-decay
head.** The useful low-rank object is the *write history*. With those
factors already cached for reverse execution, replaying just the erased
heads can avoid the dense fallback matrix.

## A collision in the actual kernel

[The executable](../../scripts/epoch27/decay_rank.rs) constructs two states
through ordinary ChunkBuf steps. Use two dimensions, one head, W = 8 and
exact rounding with decayed error feedback. In the first chunk use key
e₂, alpha = beta = 1/2, seven zero values and a final value of +e₁ or −e₁.
The resulting Q24 base matrices differ only in entry (2,1), which is
+2²³ or −2²³.

In the next chunk use e₁ for every key and query, identical nonconstant
values, beta = 1/2 and alpha = 1/8. Every old projection along the new key
agrees. All eight write vectors and readouts agree. The Q20 base decay
visits 131072, 16384, 2048, 256, 32, 4, 1 and 0. After the flush even
`state_bit_eq` agrees. The same test also passes with an exact zero gate.
The signs of the prior matrices cannot be distinguished from this record.
This example concerns a key projection. It does not rule out side
information that encodes previous updates.

For intuition, the unrounded one-step update with keys indexing rows is

    M′ = α (I − β k kᵀ) M + β k vᵀ.

For unit k the parallel direction scales by α(1−β), the others by α.
The projector case takes β = 1. With β = 1/2 and α = 1/2 the example's
old value 1/2 along a matching key reads back as 1/8 for a zero write
target. With β = 1 it reads back as zero. A zero α can erase every
direction. Multiple rounded steps cannot be inverted by applying the
single-step real-valued identity.

[ChunkBuf's actual flush](../../hfhss/crates/bonsai-model/src/layer_rns.rs)
combines the Q24 matrix M and residual R as Z = S M + R, S = 2²⁰.
With exact rounding, feedback enabled and no wraps, the elementwise rule is

    round(x) = floor((x + S/2) / S)
    Z′ = round(g Z) + 64 Σₜ kₜ d̃ₜᵀ
    M′ = round(Z′)
    R′ = Z′ − S M′

Here g is the running, repeatedly rounded Q20 decay. The integer d̃ₜ is
the recorded delta after its rounded suffix decay. For g = 0 the old
base term vanishes completely. Earlier deltas may still contain some
observations of that base. The collision above shows why even keeping
all those deltas is insufficient in general for a local inverse.

## What happened on the 27B trace

At the second flush, 69 of 2,304 value heads lost their base term.
No input alpha was literally zero. Four heads had an alpha rounding to
Q20 zero and the other 65 lost the product during accumulation. For all
69, a 16×16 minor of the old M had rank at least two modulo 1,000,000,007.
For 68, the same lower bound held for old Z. These are lower bounds on
rational rank. The rank checks describe the real states, while the
collision establishes the ambiguity.

At this particular boundary the old Z came from a single eight-write
chunk starting at zero. Its exact factorization fits in eight key and
delta pairs per head. Across the affected heads the necessary prior
factors occupy 528,384 payload bytes with shared keys and checked i32
values, versus 18,087,936 bytes for their old M and R. That comparison
assumes the affected set is known. During live generation the prior
factors for *all* heads must remain available until the next chunk's
gates are known, or be reproducible. After more chunks the repeatedly
rounded old base generally does not admit the same eight-term shortcut.

## Reverse execution

The benchmark materializes the eight completed W = 8 boundaries in the
first 64 processed positions of the 64-draw teacher fixture. This includes
the prompt. The remaining four positions are an incomplete chunk and
require no dense flush. Every method walks backwards from position 64
through positions 56, 48, 40, 32, 24, 16, 8 and 0. Each step compares the
entire ChunkBuf state against a reference snapshot in every recurrent
layer, including both matrices, empty buffers, decay metadata, cursor,
peak bits and wrap count. This measures **recurrent boundary reversal**.
It omits within-chunk activations, convolution, attention, feed-forward
work, projections, gradients and any cryptographic protocol.

All methods cache the same per-chunk keys, suffix-decayed deltas and
gate products, checked to fit 32-bit elements. A boundary needs its
prior peak-bit count too. For g > 0, the inverse saves the low
20 − floor(log₂ g) bits of each old Z element. It subtracts the known
write and selects the unique preimage with that residue, using the
[exact quotient](../../scripts/epoch27/rollback.rs). For g = 0, it
either copies an explicitly saved prior head or regenerates just that
head from the earlier cached factors. The latest earlier zero is a
valid restart point because the write at that boundary is known.
The first old state is always zero. Pure replay redoes this calculation
for every head at every boundary, with an optional dense midpoint
checkpoint at position 32.

### Measured tradeoff

The 64-draw portable run checked 15,892,480 logit values under independent
teacher forcing. Of 16,128 head flushes with an existing base, 521 had
g = 0. None had an exact zero alpha. Of these, 31 had a gate that quantized
to zero and 490 lost only the accumulated product. All four methods matched
the reference on all 384 layer boundaries.

| Reversal method | Retained payload MiB | Reverse seconds |
| --- | ---: | ---: |
| Factors alone, replay from zero | 96.12 | 5.909 |
| Factors and one checkpoint at position 32 | 672.12 | 2.648 |
| Factors, tags and saved zero heads | 317.33 | 2.150 |
| Factors, tags and replay of zero heads | 187.08 | 2.220 |

One isolated, single-threaded release trial on persvati took 4.144 s for
the GDN forward steps, plus 0.037 s to cache factors and 0.143 s to pack
tags. Resolving the 521 erased heads with 672 cached head updates took
66 ms inside the 2.220 s reverse. In this trial **selective replay saved
130.25 MiB at about 70 ms additional reverse time** compared with copying
the erased heads. A second trial overlapping teacher validation took
2.742 s versus 2.644 s. These are local CPU timings. The difference
does not predict a request-level speedup. A normal forward request
does not need to regenerate all its prior states.

The table sums measured per-layer factor capacities (100,737,024 bytes
total), frame headers (49,152), optional tags (95,254,528) and their
offsets (129,024), plus dense matrix and residual payloads where
applicable. It includes all eight sets of factors even though a reverse
from the known final state can omit some. The reference harness holds one
layer at a time and uses its saved reference states as the source for
the midpoint and dense-head controls. It checks equality outside the
timers. Payload excludes live state, fixture inputs, oracle snapshots,
allocator overhead and dense-vector metadata. A single complete dense
checkpoint is 576 MiB. Seven intermediate checkpoints alone would be
4,032 MiB. These are payloads across the model, distinct from the
149 MiB peak resident size of the layer-serial test process.

## Reproduction

Use a private directory and the pinned public model from the
[rollback controls](../../scripts/epoch27/rollback.md). In that recipe,
set the capture count to 64 instead of 16, leaving the existing
`ROLLBACK_CAPTURE=1` switch in place. The five-row prompt and 63 later
single-row calls are archived, while the independent 68-row audit is
excluded. Never publish the raw activations. With the same build path
and private `work` directory, run

```sh
export SWARM_MEM_MAX=12G
swarm-build taskset -c 0-3 rustc --edition=2021 -O \
    -L "dependency=$build/release/deps" \
    --extern "bonsai_model=$build/release/libbonsai_model.rlib" \
    scripts/epoch27/decay_rank.rs -o "$work/decay-rank"
swarm-build taskset -c 0-3 "$work/decay-rank"
swarm-build taskset -c 0-3 "$work/decay-rank" "$work/raw" 2
swarm-build taskset -c 0-3 "$work/decay-rank" "$work/raw" 8
```

The no-argument run requires no model weights or activation archive.
The two-chunk run also accepts the earlier 16-draw fixture.
