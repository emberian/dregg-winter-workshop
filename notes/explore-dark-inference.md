# Dark inference: where the time goes, what could change it, and LPN-masked delegation

## 1. Answer first

There are two dark paths, and their bottlenecks differ.

* **Delegated matmuls (the 470x figure).** In the Dark-PoUW hook, every `PTQ1_0` matmul runs on Compact Matrix-LWE
  ciphertexts at a miner, while norms, attention, recurrences and sampling stay in cleartext at the client. Of the
  106.9 ms in a `T = 4` call, 46.2 ms is the LWE masking itself: encryption (21.8), custodian partials (19.6), CRT
  and joint rounding (4.8). Another 56.3 ms is PoUW machinery: commitment (4.3), header noise and `A'` (25.9), GPU
  mining (11.0), denoise (12.8) and settlement (2.3).
  Source: `notes/bonsai27b-mtp-dark-gpu.md` section 6.
* **The fully dark 3-custodian layer.** In `bonsai27b_full_layer0_3proc` (verified, 48 tokens, one EPYC-Milan box,
  `validation/results/bonsai27b_3proc_epyc_milan_dealer_native.json`) the ternary projections are local and cost 0 bytes
  and 3.6 s. The stages built on spline gates (SiLU, exp, rsqrt, sigmoid) take 35.6 s of the 44.7 s summed
  stage time (80%); the four largest are `silu_mlp` 14.7 s and 1.09 GB, `silu_conv` 6.3 s, `gated_norm` 6.1 s and
  `decay_exp` 5.2 s. Each SwiGLU element costs about 1.3 KB of custodian-0 traffic, for three
  verified field-to-ring truncations, one 256-bucket vector spline and one Beaver product.

LPN masking with exact sparse-noise cancellation (Braverman-Newman, arXiv 2502.13060) attacks the first path's
masking term, and this lane built it: `crates/dark-pouw/src/lpn_mask.rs`. On the same box, weights, input and
thread count as the shipped five-plane Matrix-LWE path (section 4):

* the miner's work is 4.7-6.4x smaller (one `i32 x i8 -> i64` GEMM against five residue planes plus a lift GEMM);
* online latency without settlement is 6-10x smaller, because all custodian work is input-independent and moves
  offline;
* total work, offline included, is 2.3-3.3x smaller;
* the output is exact, with no `Delta`, no joint rounding, no decryption-failure budget and no `2^16`-row sample
  cap.

That is one order of magnitude on per-call latency, not the two-plus that would close the 470x. What is left of
the hook call after this change is PoUW work (commitment, header noise, mining, denoise), which this lane did not
touch. The fully dark layer is untouched too: its projections were already free. Section 3 lists what would move
each of those, with cost models.

## 2. The construction

Public: `L^T in F_p^{n1 x K}` from a seed, `p = 2^31 - 1`, and `L^T W` per weight (`LpnWeightHint`, which owns
the weight). Per batch of `T` rows and before any input exists, custodian `c` draws `H_c` (uniform, `T x n1`) and
`S_c` (exactly `t` uniform non-zero entries per row). From them it forms `M_c = H_c L^T + S_c` and
`C_c = H_c (L^T W) + S_c W`, which costs `(n1 + t) N` per row.

Online:
1. Custodian `c` sends `x_c + M_c`.
2. The miner returns `Y = (sum_c x_c + M_c) W mod p`.
3. Each custodian computes its probe partial from its own message, and `Y` is accepted when `Y r_l` equals the sum of
   the partials for four secret probes.
4. Custodian 0 keeps `Y - C_0`, the others `-C_c`.

The shares sum to `X W mod p`. The hint checks `2 * 128 * max_n ||W_n||_1 < p` from the weight's entries, so the
centered lift returns the integer product.

**Who knows what.**
* Miner: `L`, `W`, `X'`. Even with one custodian's view, `X'` carries two other LPN masks with fresh secrets per
  row, so under decisional LPN over `F_p` it is indistinguishable from uniform.
* Custodian: a uniform input share, its own mask material, and `Y`. `Y` gives `X'` when `W` is injective, and `X'`
  is still masked by the other two custodians' masks.
* Client: `X W`.
* Integrity: against a malicious miner it is `p^-4` per product. A key retires after its first rejection and its
  settlements run one at a time, so the miner gets one wrong attempt per key (at most `p^-4` per key generated), and
  the count is non-adaptive, as the Lean statement assumes. Integrity is against the miner alone: the custodians
  hold the probes, so one that leaks `r` or `W r` lets the miner forge, and the shares carry no MACs, the same level
  as the hook's 3-party combine.
* Binding: the hint owns its weight and records the `L` it was computed under, in private fields set only by the
  constructors. Custodians refuse a hint from another `L`, because the probes involve only `W` and would not see the
  wrong correction (test `offline_refuses_hint_of_another_l`). Every message, partial and correction carries the
  call id of its input sharing. `settle` refuses partials of different calls, which the probes alone would accept
  as the product of a mixed `X'` (test `settle_refuses_partials_of_different_calls`), and `unmask` refuses another
  call's or another batch's settlement.

**Parameters, and the review finding that changed them.**
* `n1 = 1024`. Any `n1 + 1` columns of `L^T` give a dual word `v` for free, and `v . X'` vanishes with probability
  `q(m) = C(K - m, t) / C(K, t)` above the uniform `1/p`. The advantage per check is `q(m)`, counted over
  (row, dual vector) pairs.
* A random `[K, K - n1]` code over `F_p` also has lighter dual words: about `C(K, w) (p - 1)^(w - 1) / p^n1` of
  weight `w`. The first version sized `t` for weight `n1 + 1` only. An independent review (Grok) pointed out the
  lighter words, which left `2^-109` to `2^-115` per check at the floors below.
* `t` is now sized at the floor `m*`, below which dual words exist with probability at most `2^-40` over `L` (`m* = 913,
  905, 864` at `K = 5120, 6144, 17408`), treating the light words as free to find. That gives `t = 437, 539, 1681`
  and `q(m*) <= 2^-130`; the free weight-`n1 + 1` words sit at `2^-148` to `2^-155` (`deployed_free_words_ok`).
* Lee-Brickell ISD, the best attack in `CryptographicEstimators`' `SDFqEstimator`, costs 178.2 / 179.7 / 187.0 bits
  (`spikes/lpn_mask_estimate.py --estimator`).
* The assumption is decisional LPN over a large prime field in the few-samples regime. It is a standard assumption
  (VOLE PCGs rest on it), but it has had less cryptanalysis at these sample counts than LWE. Section 5 lists what is
  still unverified.

**Tests** (`cargo test --lib lpn_mask`, 12 tests, all on toy sizes):

* exact round trip with `-128` inputs;
* integrity: `Y + 1` at one entry is rejected and retires the key; with zero probes it is accepted and the
  client's output is wrong at exactly that entry;
* partials out of order are refused;
* a correction for another weight is refused, and so is a hint built under another `L`;
* a wrapping column whose cached norm claims 1 is refused (the first version read the cache and accepted it);
* a correction refuses another batch's settlement;
* partials of two different calls are refused.

The two attacks behind the parameters are run and match their formulas:

* Prange: mean trials 1.94 vs 1.83 +- 0.09, and 6.62 vs 6.75 +- 0.44.
* Dual distinguisher on 20000 rows: hit rate within 4 sd of `q(n1 + 1)` and more than 4 sd from `q(n1)` (2918 vs
  2883 +- 50, off-by-one 3603; 605 vs 599 +- 24, off-by-one 899). It catches 3000 of 3000 rows at `t = 0` and none on
  uniform rows.

**Lean** (`lean/Hfhss/LpnMask.lean`, single file, 542 MB). All of these are about the objects of the Rust code:

* `m31_is_prime` (Lucas).
* `lpn_settlement_sound`: it instantiates the existing `leg_k_count_mul_le`, because each Rust probe is
  `legAccept m31 Xp W Y`.
* `lpn_output_congr` and `lpn_output_exact`: the reconstructed output is the integer `X W`, given the settled
  product, the share, mask, hint and correction relations, int8 inputs and the hint's `L1` check (the `L1` bound
  `xw_bound` is proved). `lpn_wrong_output_rare` composes the two: a wrong output means the probes accept for at
  most `p^(4N) / p^4` tuples.
* `deployed_dual_ok`, `deployed_t_minimal` and `deployed_free_words_ok`: `Bool` checkers closed by `rfl`.

The chain link this closes is "settled product implies exact client output" for the delegation. It does not
mechanize the hypergeometric identity behind `q(m)` or the first-moment count behind `m*`. Pseudorandomness of the
masks is the assumption.

## 3. What was considered

Costs are per output row at `T = 1`, against the plain product of `K N` int8 MACs (`gate|up`: 178M), or measured on
our own code. No comparison with external systems is made.

| Construction | Attacks | Cost model / measurement | Assumption | Verdict |
|---|---|---|---|---|
| **LPN-masked delegation** (built) | hook masking term | miner `1x`; custodians `3 (2 n1 (K + N) + t N)` `i32` MACs (the 16-bit limb split doubles the `n1` terms): `1.6x` for `gate\|up`, all offline; online `O(T (K + N))` | decisional LPN over `F_p` | Built. Measured 6-10x lower online latency and 2.3-3.3x less total work against Mlwe5 (settlement excluded). |
| Mlwe5 / CMLWE restructured: `A S_p` and `A U_p` moved offline (both are input-independent) | same | online = miner `6x` (five planes plus the lift; measured 47.7 ms vs LPN 8.8 ms at `T = 1`); custodians `3 * 2 d (K + N)` (`2.75x` for `gate\|up` at `d = 2048`; measured 25.5 ms vs LPN's 13.4 ms offline) | LWE (better studied) | Not built. It keeps planes, `Delta`, rounding and the sample cap, and LPN beats it 5.4x on the miner. It remains the fallback if LPN at these sample counts falls. |
| Recursive trapdoored matrices (B-N Protocol 3; Vaikuntanathan-Zamir 2502.13065) | custodian offline term | would move the dense `H (L^T W)` term (about three quarters of custodian work) to the miner under another masking level, at one more round per level | LPN | Not built: the custodian work is already offline, so this buys throughput, not latency. |
| FHE for the whole forward (our C127 `ct x ct` GPU datapath as the cost reference) | the client's cleartext ops | one relinearization 28-36 ms on the RX 6750 XT (`notes/gpu-fhe-rx6750xt.md`). Assuming 4608 slots, SiLU alone (about 5 levels on 4 ciphertexts per layer) is about 0.6 s per layer per token before any bootstrapping, so tens of s/token | RLWE | Lost: slower than either dark path before bootstrapping is counted. |
| Fused truncate-and-LUT FSS gates over `Z_{2^k}` (the FSS-for-ML line: open `x + r` over the ring and key the DPF on the top bits) | 3PC `silu_*` stages | would remove two of the three verified field-to-ring truncations per SwiGLU element. The measurement does not separate the truncations' share of the 1.3 KB; the 3-process note attributes about a third of the layer's bytes to the precondition range checks alone. So: a constant factor of unmeasured size | DPF/PRG | Worth doing; constant factor, not built. |
| int8 static-scale activations before each nonlinearity | 3PC `silu_*` stages | an 8-bit value is its own LUT index, which removes the 41-to-22-bit verified truncation. The hook path's int8 activations give 0.80% mean relative error per matmul and the stock greedy tokens | none new | Worth doing with the above; accuracy at the nonlinear inputs is unmeasured. |
| Encryption-friendly architecture (Rho-Cheon 2410.02486: Gaussian-kernel attention, LoRA) | nonlinear count | the paper reports `2.3x` inference in its HE setting. For Bonsai, replacing SiLU with a quadratic turns the 1.3 KB gate into one Beaver product (tens of bytes), more than `10x` on the largest stage | none new | The only model-side lever above 10x on the 3PC path. It needs fine-tuning a 27B model and re-validation, so it is out of this lane's reach. |
| Silent PCG correlations (Ring-LPN, `dark-pcg-custody`) for the dealer-free mode | dealer-free `25.9x` | Beaver triples can come silently (`pcgcorr.rs` already does this); DPF keys cannot | Ring-LPN | Already partly in the tree; DPF key generation dominates the cost. |

## 4. Measurement

Release build with `-C target-cpu=native` on an EPYC-Milan box (32 vCPU, 16 threads, load average 3-10 during the
run). Real layer-0 weights (`lq = 12`): `gate|up` stacked (`K 5120 x N 34816`) and `down` (`K 17408 x N 5120`). The
input is a clipped rounded Gaussian int8 whose sigma keeps every row inside Mlwe5's message window (32.0 for
`gate|up`, 13.5 for `down`; LPN has no such window). Times are medians of 3 reps after a warm-up, and every rep is
checked exact against an independent `i64` product. Data: `validation/results/lpn_delegate_bench_epyc_milan.json`
(binary at 701764d; two earlier runs at 0eee8ea and 228b38e, with smaller `t`, give the same ratios within 15%).

| Weight | `T` | Mlwe5 miner | Mlwe5 custodians | Mlwe5 settle (public) | LPN miner | LPN online rest | LPN offline (max custodian) |
|---|---:|---:|---:|---:|---:|---:|---:|
| gate\|up | 1 | 47.7 | 25.5 | 241.1 | 8.8 | 0.3 | 13.4 (4.7) |
| gate\|up | 4 | 77.9 | 41.6 | 227.6 | 12.3 | 1.4 | 26.7 (9.0) |
| gate\|up | 16 | 187.5 | 114.7 | 242.0 | 31.1 | 3.4 | 74.5 (24.9) |
| gate\|up | 48 | 502.6 | 317.7 | 260.6 | 79.0 | 8.4 | 198.8 (66.5) |
| down | 1 | 32.7 | 20.2 | 109.7 | 6.0 | 0.5 | 11.2 (3.9) |
| down | 4 | 49.3 | 29.6 | 113.2 | 8.9 | 2.4 | 17.4 (5.8) |
| down | 16 | 98.2 | 72.4 | 111.1 | 20.2 | 6.9 | 43.2 (14.5) |
| down | 48 | 232.3 | 193.0 | 121.5 | 48.9 | 19.3 | 117.0 (39.4) |

All times are in ms. Mlwe5 "custodians" is encryption plus distributed decryption with joint rounding, all of it
online as shipped. LPN "online rest" is input sharing, masking, probe partials, settlement and unmasking.

**The settlement column measures a different property.** `settle_q5_lift` is public: its probes are derived from
the statement after `Y`, so every call makes a fresh pass over `W` in extension fields. LPN's probes are a
designated-verifier secret with `W r` precomputed once per weight. Mlwe5 could use designated probes too, and LPN
would pay a similar pass for public settlement. The ratios in section 1 therefore exclude settlement. Counting it
as shipped, the `T = 1` online gap is 314 vs 9 ms for `gate|up`.

One-time costs per weight: Mlwe5 keygen, hints and planes take 6.7 s with 856 MB of hints for `gate|up`. LPN's
`L^T W` takes 1.9 s and 143 MB (public, so the miner or anyone can compute it). Wire bytes: Mlwe5 sends `40 + 5 T K`
to the miner and gets `9 T N` back. LPN sends `3 * 4 T K` (or `4 T K` aggregated at one custodian, plus `8 T K`
between custodians) and gets `4 T N` back.

## 5. Open

* **PoUW over LPN-masked operands.** The hook's remaining 56 ms per call is mining, header noise, commitment and
  denoise on 7 planes. With M31 operands the miner would have 4 byte-planes, and the PoUW construction from
  arbitrary matmuls (arXiv 2504.09971, which also uses trapdoored matrices) is the design to read. Not started.
* **Hook integration.** `lpn_mask` is not wired into the llama.cpp hook; the hook's per-call numbers above are its
  current CMLWE path. The projection "46.2 of 106.9 ms becomes offline" is arithmetic on measured stages, not a
  measurement.
* **Fully dark path.** The 3PC nonlinear gates are unchanged. The fused truncate-and-LUT gate and int8 nonlinear
  inputs (section 3) are the next constant factors; a polynomial SiLU needs a fine-tuned model.
* **Cryptanalysis still owed.**
  * The first-moment floor `m*` is a heuristic count over a uniform `L`; the seed-derived `L` is assumed to behave
    like one.
  * Attacks that use the int8 structure of `X` together with the sparse noise are covered only by the reduction
    (any attack on `X + M` is an attack on `M`).
  * Neither the hypergeometric identity nor the first-moment count is mechanized.
* **Custodian integrity.** Shares carry no MACs, so a deviating custodian can shift its own share undetected, as in
  the hook's combine. The 3-process layer's SPDZ-style MACs would carry over, but are not wired in.
* **Output conversion.** The output is additive shares mod M31. Feeding them into the `F_p61` 3PC layer needs a
  share conversion; the client-reconstruct case (the hook) does not.

## 6. The wrap-free table SwiGLU gate: falsifier verdict and cost model

The proposal (outside-model response 3, §I) targets the 3-custodian layer's nonlinear wall. It keeps the MLP input
`int8`, so that `g' = g 2^c + 2^30` stays in `[0, 2^31)` by `xw_bound`. It then opens `g' + r` and reads a
2,049-bucket table at `floor(g_hat / 2^20) - floor(r / 2^20)`, with outputs in `[-63, 63]`, and truncates only
after `down_proj`.

**Accuracy** (`crates/dark-pouw/src/bin/nonlinear_falsifiers.rs`, cleartext). The table index is computed exactly as
the masked opening yields it: the floor plus the carry of the low 20 bits against a fresh uniform mask. Only the MLPs
are replaced; there is no rotation. Qwen3.5-0.8B: 10 held-out passages, 649 scored tokens and 659 positions, with
scales calibrated on a separate text. Data: `validation/results/nonlinear_falsifiers_lut_{qwen,bonsai}.json`.

| Qwen config | input headroom | ppl | top-1 agreement with f32 | inputs over the calibration max (protocol aborts) |
|---|---:|---:|---:|---:|
| f32 reference | | 7.000 | 1.000 | |
| int8 MLP input, exact SiLU | 1 | 7.057 | 0.956 | 270 |
| int8 MLP input, exact SiLU | 2 | 7.084 | 0.915 | 0 |
| table, 2,049 buckets, `[-511, 511]` | 1 | 7.309 | 0.901 | 264 |
| table, 2,049 buckets, `[-511, 511]` | 2 | 8.271 | 0.759 | 0 |
| table, 4,097 buckets, `[-511, 511]` | 2 | 7.176 | 0.856 | 0 |
| table, 4,097 buckets, `[-63, 63]` | 2 | 7.597 | 0.863 | 0 |

Bonsai layer 0, MLP output against f32, over the same passages (2,240 tokens):

| config | cos |
|---|---:|
| int8, headroom 2 | 0.99985 |
| 2,049 buckets, headroom 2 | 0.99762 |
| 4,097 buckets, headroom 2 | 0.99925 |

* **The proposal as specified is dead.** At the input scale where no evaluation input exceeds the calibration range
  (headroom 2), the 2,049-bucket table costs 18% perplexity and a quarter of the top-1 tokens on Qwen. At headroom
  1, 264 of 56.7M inputs exceed the range, and each would be a range-check abort in the protocol: almost every
  passage aborts.
* **Why.** The bucket width is fixed by the worst-case bound `128 ||W_j||_1`, not by the gate values that occur.
  It is 0.28 of the mean `|g|` at headroom 1, and halving the input scale doubles it.
* **What survives.** 4,097 buckets (a 13-bit DPF domain with the mask split `2^19 / 2^13`, which the gate code and
  the Lean file do not implement; they cover the 2,049-bucket split) with outputs in `[-511, 511]`: +2.5% perplexity against
  f32, and 85.6% top-1 agreement against 91.5% for the int8 input alone. `[-63, 63]` adds another 6%. A first run
  on 268 tokens showed +0.7% at 2,049 buckets; the larger eval set shows that was noise.
* dark-quant's rotated W8A8 runs (`spikes/quarot_static_int8.py`, the same table construction) are the place to
  test whether a Hadamard rotation narrows the gap.

**Bytes.** Making the gate exact against a corrupt custodian needs the dealer's mask in ranged parts:
`low < 2^20`, `mid < 2^12`, `high < 2^29 - 2^22`. That means 61 dealt, MAC'd and bit-checked mask bits, products
for `omega^-mid` (binding the DPF point) and for the range of `high`, two DPF keys and the one-hot check
(`crates/dark-nonlin/src/wrapfree_lut.rs`, `CostModel`). At the per-bit cost of this repo's dealt bits, that is
about 2.2 to 2.7 KB offline and about 70 B online per gate. Today's verified path costs 1,304 B per SwiGLU element,
544 B of it online (`bonsai27b_3proc_epyc_milan_dealer_native.json`). So the fused gate's protocol ideal is about 5x
lighter online, about 2x heavier in total, and the extra bytes are input-independent.

**Compute.** `bench_wrapfree_lut` times the core (dealing, plus both evaluators' `EvalFull` and table dot product)
against today's 256-bucket quadratic spline. Result pending.

**Lean** (`lean/Hfhss/WrapFreeLut.lean`, 1.4 GB). At the real `p61 = 2^61 - 2^54 + 1`:
* `gate_shift_in_range`: composed with `LpnMask.xw_bound`, `g' = g 2^c + 2^30` is in `[0, 2^31)`.
* `mask_le`, `mask_parts_unique`: the ranged parts give `r <= p - 2` and are `r`'s own digits.
* `no_wrap_of_ge`: an opened value at or above `2^31` is the integer `g' + r`.
* `open_injective`: with the mask uniform on `[0, p - 2]`, the retry bit is within `1 / (p - 1)` of independent of
  `g'`. That count is on paper.
* `lut_index_faithful`: at the honest DPF point the index is `floor(g' / 2^20)` plus the carry, at most 2048.
  `lut_index_at_shift`: an off-by-one point moves every index.
* `index_faithful_unless_forged`: composed with `mac_stream_forgery_le_one`, for a point the binding check ties to
  `r_mid`. That binding is a hypothesis here; its check is not built.
* `swiglu_down_bound`, `swiglu_down_no_wrap`: one truncation after `down_proj` is exact when
  `2 * 511 * 128 * l1u * l1d < p`, and `int8_envelope_fits` holds for every `int8` weight at the Bonsai shapes.
  These are about the planned integer down path, which is not built.
