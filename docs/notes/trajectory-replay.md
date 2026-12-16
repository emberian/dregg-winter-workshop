# Exact replay of a returned 27B sequence

A local buyer checked **64 greedy decisions in 16.04 s** from a 256-byte
answer. The same packed implementation took 24.82 s at width 1. Knowing
the sequence bought a **1.55×** speedup with the same arithmetic and
weights. Stock sequential generation took 46.75 s. The combined 2.91×
gain includes a change in weight layout and SIMD kernel.

[Measurements and public answer](trajectory-replay.json) ·
[Replay harness](../../scripts/epoch27/trajectory_replay.rs) ·
[Packed kernel](../../scripts/epoch27/trajectory_replay.packed.rs)

## What changed

The buyer fixes the public coffee prompt, draw count and zero-temperature
sampling policy. The original portable engine performs prefill and then
one step per subsequent draw. Once the answer is known, a forward call
can process more than one new decision. The first call consumes the
prompt and the first *width − 1* claimed IDs. Later calls start with the
last ID checked by the preceding call. The final ID is checked as a
decision and never read as an input. The recurrence still runs causally.
The model's ChunkBuf width stays at 8 throughout.

The [stock kernel](../../hfhss/crates/bonsai-model/src/fast_lm_head.rs)
uses a specialized single-row path. Its multirow path on this x86 host
uses AVX2 for PTQ1. A 24-draw stock control took 19.864, 19.830 and
20.802 seconds at widths 1, 8 and 24 respectively. Reducing the number
of trunk calls by 24× did little for total work.

The new path packs 256 trunk matrices into groups of 16 output columns,
using positive and negative bit planes as in [the existing field scan](../../scripts/epoch27/scan_fast.rs).
For a signed 10-bit activation integer a, the low digit is the signed
low byte and the high digit is floor((a+128)/256). A single decoded
weight vector feeds up to eight rows of two AVX-512 VNNI dot products
each. Unsigned weights use a +128 bias. Subtracting 128 times the input
row sum after recombination cancels it. Individual digit sums fit i32.
The biased recombination can overflow, so recombination and correction
use wrapping arithmetic. The result is unique as a signed i32 because
17408 × 511 × 127 is below 2³¹. The local vocabulary head and portable
mixer are unchanged.

## Measurements

| 64-draw schedule | Trunk calls | Trunk projection s | Whole s | Draws/s |
|---|---:|---:|---:|---:|
| Stock serial | 16,384 | 32.430 | 46.753 | 1.37 |
| Packed 1 | 16,384 | 10.894 | 24.818 | 2.58 |
| Packed 4 | 4,096 | 5.059 | 18.574 | 3.45 |
| Packed 8 | 2,048 | 4.210 | 16.704 | 3.83 |
| Packed 16 | 1,024 | 3.965 | 16.645 | 3.84 |
| Packed 64 | 256 | 3.650 | 16.039 | 3.99 |

One trial per width on the shared Ryzen AI 9 HX PRO 370. Six persistent
threads each had a distinct CPU among 0–5. An initial scheduling pilot
placed all six on one CPU and was stopped before producing any results.
The tables include fresh state creation, prompt processing, recording
hidden boundaries and logits, the vocabulary projection and greedy
checks. They exclude final comparisons across runs, a 2.24 s model
load and an 8.57 s pack. The packed data adds 6,287,392,768 bytes while
retaining the GGUF tensors. Including packing, a whole replay took
24.61 s. There is little reason to choose between nearby widths on the
strength of a single timing. At width 64 only 3.65 s of the 16.04 s
went to trunk projections. Further work should separate the head and
the sequential state update costs.

## What was checked

The 64-draw reference used 70 causal rows. Each differential run matched
15,892,480 logit words, 22,937,600 hidden words across 64 layers, and
all decisions. Hidden rows were reconstructed from embeddings and both
ordered residual additions and checked against each call's returned
final hidden row. Final `state_bit_eq` includes the position, GDN
buffers and counters, convolution tails, KV caches and unused MTP
state. No GDN wraps occurred. These comparisons use exact bits.

A separate process accepted the public 64-ID answer in 14.73 s after
2.15 s of loading and 7.60 s of packing. A fresh 24-draw check rejected
the single substitution 11190 → 46368 at index 19, the
[close coffee decision](epoch27-teacher-exact.json). Changing just the
last ID from 3874 to 3875 failed at index 23. Supplying 64 IDs for a
24-draw request failed the exact length check. The synthetic
kernel test also exercised a biased dot exceeding signed i32 and all
four microbatch sizes in one 15-row projection.

The standalone checker recomputes the trajectory locally. It needs only
the IDs from a provider. Matching IDs establish the greedy result under
the buyer's evaluator. They cannot show which internal states a provider
actually produced, or distinguish a hidden intervention with the same
answer. Proving such a claim would require a binding between provider
states and the checks. The differential traces here are local controls.
The result does not transfer to [other arithmetic](whole-bonsai.md).

## Reproduction

On Linux x86-64 with AVX-512 VNNI, set `deps` to the warm Cargo
dependency directory and `model` to the pinned GGUF. The specific
library names identify the ABI-compatible build used here. Set
`private` to a fresh private directory. Run from the repository root.

```bash
export SWARM_MEM_MAX=16G RAYON_NUM_THREADS=6
echo "e0fc5f3d47b9c926d52677d303b19df356a2376614b3e1cb9973865fc04ca431  $model" |
  swarm-build taskset -c 0-5 sha256sum -c -
compile=(swarm-build taskset -c 0-5 rustc +1.99.1 -O -C strip=debuginfo
  --edition=2021 -L dependency="$deps"
  --extern dreggference_node="$deps/libdreggference_node-3c6870c2eba177a2.rlib"
  --extern dark_3pc_core="$deps/libdark_3pc_core-50ec665d351e6f5d.rlib"
  --extern bonsai_model="$deps/libbonsai_model-88dec517af79aba5.rlib"
  scripts/epoch27/trajectory_replay.rs)
"${compile[@]}" --test -o "$private/tests"
swarm-build taskset -c 0-5 "$private/tests" --test-threads=1
"${compile[@]}" -o "$private/check"
check=(swarm-build taskset -c 0-5 "$private/check" "$model")
"${check[@]}" 24 8 24
"${check[@]}" 64 pack 1 8 64 4 16
```

The checker's `--verify` mode skips serial generation and accepts an
ordered stream of little-endian u32 IDs on stdin. The prompt is fixed in
source. The buyer supplies the draw count and replay width separately.

```bash
python3 - "$private" <<'PY'
import json, pathlib, struct, sys
answer = json.load(open("docs/notes/trajectory-replay.json"))["answer"]
folder = pathlib.Path(sys.argv[1])
(folder / "good").write_bytes(struct.pack("<64I", *answer))
answer[19] = 46368
(folder / "edited").write_bytes(struct.pack("<24I", *answer[:24]))
PY
"${check[@]}" 64 --verify 64 < "$private/good"
"${check[@]}" 24 --verify 24 < "$private/edited"  # expect rejection at 19
```
