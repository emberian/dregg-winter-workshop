# What can survive an encrypted step?

The [whole-model follow-up](whole-bonsai.md) measures a practical use for reversible updates in speculative generation and compares it with delaying the last flush.

These experiments extend the [stack checker](vfhe-ffn.md) and the [TPU work](tpu-bonsai.md). The first one ran against the 27B model. The others use extracted encrypted operands or algebraic controls.

## A small record of what the recurrent state forgot

A ChunkBuf flush with exact Decayed Error Feedback stores a rounded matrix m and a remainder r. Pack each entry as Z = S m + r with S = 2²⁰. Given the exact accumulated write U and head decay g, the next packed entry is

    Z′ = U + floor((g Z + S/2)/S).

For g>0 a fixed result leaves a bounded interval of possible old integers. Save the old remainder modulo 2ᵇ, with b = 20 − floor(log₂ g). That residue identifies the only possible old Z in the interval. [Lean proves exact restoration](../../hfhss/lean/Hfhss/ChunkInverse.lean) for canonical remainders, exact truncation, correct inputs and unbounded integer arithmetic. The implementation must separately exclude overflow. At zero decay the old value is genuinely lost. This is related to [reversible recurrent networks](https://arxiv.org/abs/1810.10999).

The [16-draw 27B control](../../scripts/epoch27/teacher.rs) crosses the eight-position boundary twice. The first flush starts from a known zero state. For the second, a diagnostic copy performed the final step with the flush deferred by one position, so it could independently reconstruct U from the completed factor lists. The original state used the normal flush. With 48 recurrent layers and 48 value heads per layer, the result was identical in sequential and teacher-forced runs. All 3,973,120 logit entries matched by digest.

| Second flush, same fixture | Result |
|---|---:|
| Nonzero decay heads | 2,235 / 2,304 |
| Matrix entries exactly restored | 36,618,240 |
| Nonzero low-bit tags among restored entries | 4,657,138 |
| Sum of per-head bit widths | 7,732 |
| Packed low bits at 128² entries per head | 15,835,136 B |
| Full two-i64 fallback for 69 zero heads | 18,087,936 B |
| Estimated matrix storage | **32.35 MiB** |
| Existing two full matrices | 576 MiB |

This measures real decays and restoration. The packed allocation is calculated, not a measured reduction in live memory. The experiment itself retains full states for comparison. The completed keys, deltas, decay anchors and counters are additional. At this width the extra last key and delta row cost 3 MiB across 48 layers. Production rollback still uses snapshots. No network proof follows from being able to reconstruct the witness.

For a repeat, work in a private source copy. Replace the sole non-speculative ChunkBuf expression `cb.step_layer_f32(&q_unit, &k_unit, v_slice, &alpha, &beta)` in dreggference-node/src/bonsai_engine.rs with the [diagnostic expression](../../scripts/epoch27/flush_probe.rs.inc). Build the instrumented node and teacher helper together, run `teacher PINNED_GGUF 16` and compare the two sets of 48 inverse records. The columns after the layer index give recovered entries, sum of bit widths, fallback head count and nonzero tag count. [chunk_inverse.py](../../scripts/epoch27/chunk_inverse.py) is the independent synthetic control.

## One write transported through time

[CounterfactualGdn](../../hfhss/lean/Hfhss/CounterfactualGdn.lean) proves that in exact ring arithmetic the difference between making one write and applying decay alone remains an outer product through a fixed suffix of subsequent updates. Transport the right vector, keeping the left vector fixed. This works with overlapping keys and both read orderings. Two length-128 vectors for 16 heads occupy 16 KiB with four-byte elements, versus 1 MiB for a full state. The proof includes a 2×2 counterexample where rounding takes the difference to rank two. The result cannot establish deletion from a quantized model or from an independently stored transcript. Later keys, values and gates must stay fixed.

## An extension common to the ciphertext primes

The [extension control](../../scripts/epoch27/pilot_extension.py) checks all 26 distinct C127 primes in the two benchmark rings. For the 1,024 ring, X⁸−6239 is irreducible in every limb. Across both profiles one can instead pick c locally from 7, 11 and 13. The polynomial X⁸−1 gives a concrete zero-divisor counterexample. For a degree-at-most-63 error polynomial fixed before the challenge, eight independent uniform 20-bit coordinates give an algebraic miss bound of 63/2¹⁶⁰ on a bad field component. The powers themselves are full field words.

The optional test on the exported gate digits checked 152 source/target groups, 22,413,312 extension coordinates, and a changed last word in each group. This demonstrates the transport of a channel fingerprint to the input side of the down projection and the homogeneous multilinear evaluation identity. It needs authenticated openings, normalization or a separate treatment of exceptional denominators, and exact bindings across limbs. It does not prove the entire switch. Run `python3 -B scripts/epoch27/pilot_extension.py DIGIT_DIRECTORY` on the [exported fixture](vfhe-ffn.md).

## A gate that preserves a code

[product_code.py](../../scripts/epoch27/product_code.py) rearranges the existing 5,120→17,408 expansion into 136 groups of 128 characters. There are 88 groups of dimension 38 and 48 of dimension 37. Two learned 5,120-square maps would feed fixed Walsh expansions before a bilinear product. The product spectrum occupies 114 dimensions, leaving 14 forbidden coefficients. At nine positions all 1,224 synthetic groups passed. Every tested adjacent three-symbol error was rejected. A weight-four codeword and a coherent change of the learned map both passed. Ordinary pointwise rounding broke all 1,224 clean checks. Check before rounding or account for the error word.

A finite-field Fourier alternative gets distance 54 or 56 for those widths, but degree-four product spans already fill the space. The relevant constraint is the [product Singleton bound](https://arxiv.org/abs/1305.4840). These experiments change the gate, require training and carry no quality or cryptographic guarantee for stock Bonsai.
