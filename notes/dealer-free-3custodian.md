# Dealer-free correlations, distributed keys and worst-case noise for the 3-custodian Dark-PoUW path

This note covers three changes to the 3-custodian path: dealer-free generation of the spline correlations,
custodian-local threshold key shares, and a proved worst-case decryption bound together with the finding that the shipped
parameters do not meet it. It ends with what is still open.

## 1. Which correlations need which trust

Threat model of the 3-process Bonsai binary (`bonsai27b_full_layer0_3proc`): one corrupt custodian. In every call,
custodian `d` *helps* the other two (`a = d + 1`, `b = d + 2`). The helper is a custodian, not an outside party: it
never receives an opening, so knowing a correlation does not let it see data. Below, *knows* means the helper learns the
correlation's secret values. *Trusted for correctness* means a malicious helper can make the output wrong. That case is
handled, where it is handled at all, by the MAC and sacrifice work in the `hfhss-malicious` lane.

| Correlation | Used by | Before | After this lane | Remaining trust |
|---|---|---|---|---|
| Spline mask `r`, `DPF` point `alpha = -r_top`, payload `(1, r_low, ..)`, `VdpfKey` pair | `Party::spline` (every nonlinearity) | `d` samples and deals; knows `r` | `dark_nonlin::dpf_dkg3` generates the identical correlation with `r` unknown to every single custodian; used by the binary under `--dealer-free` (default stays the dealer) | `d` supplies input-independent commodity randomness and knows none of `r`, `alpha`, `beta` or any correction word. A malicious `d` can corrupt keys; the one-hot check catches a non-one-hot vector but not a consistent shift |
| One-hot check tuples `(x, x^2, y, xy)` | spline one-hot check | `d` deals, knows `x, y` | unchanged | `d` knows them and never sees the openings `A_0 - x`, `C - y`; trusted for correctness |
| Unwrap pads `u = r_lo + bit (H + 1)` and shares of `r_lo`, `bit` | `trunc_mod`, spline input, Mode B joint rounding | `d` deals, knows `u` | unchanged | `d` knows `u`, never sees `z = V + u`. A dealer-free version needs a secret comparison `z >= u`; not attempted |
| Beaver triples / matmul correlations | `mul_map`, `square`, `matmul_pair`, `gdn_forward_sub` | `d` deals, knows the triple | unchanged | `d` knows them. Dealer-free sources exist in-repo: the replicated (CNF) silent Ring-LPN PCG in `dark-pcg-custody::silent_pcg`, or PRSS-style replicated products. Not wired |
| Threshold key shares `S_p` (Mode B, `Q5` MLWE) | Mode B encryption and decryption | each custodian process samples its own share from its own seed | unchanged | none: no process holds `S = sum S_p` |
| Threshold key shares (single-process e2e: Pt6 RLWE, Compact-MLWE, `Q5`) | `qwen35_dark_pouw_e2e`, `bonsai27b_dark_pouw_e2e` | one dealer call from one seed fixed all three shares | each share comes from its own seed (`keygen_pt6_share`, `CompactMlweKeyShare::keygen`, `Mlwe5Key::keygen_share`), and the e2e helpers draw three independent seeds | The e2e still runs in one process and holds all three shares in memory. No code forms `s_0 + s_1 + s_2` |
| All 3PC correlations of the qwen35 e2e | `qwen35_dark_pouw_e2e` | `DealerPrg` from fixed seeds (one process) | unchanged | a simulation with a trusted dealer, as its JSON states |

Pairwise seeds are the only setup: one 32-byte seed per custodian pair, sampled by the lower id and sent once. The
dealer-free spline generation uses only those seeds plus each evaluator's own entropy.

## 2. The dealer-free spline correlation (`crates/dark-nonlin/src/dpf_dkg3.rs`)

A PCG cannot output `DPF` keys, so the keys come from a distributed key generation. The design:

- **Mask without a dealer.** Evaluators `A`, `B` sample `R = k + F` bits each (`x`, `y`). The point is
  `alpha = x_top xor y_top`, the low part is `r_low = x_low xor y_low`, and the mask is `r = r_low - 2^F alpha mod 2^R`.
  This gives `r_top = -alpha mod K`, the relation `vspline_deal` uses. Arithmetic shares of each bit come from one
  commodity bit product (Beaver, *Commodity-based cryptography*, STOC 1997): `H` deals `(u, [uv])` to `A` and
  `(v, [uv])` to `B`, and the evaluators exchange `x xor u` and `y xor v`.
- **Payload.** `r_low^m = sum_j binom(m, j) l_A^j l_B^(m-j)`, with one commodity `OLE` per cross term.
- **GGM levels.** This follows the distributed `Gen` of Doerner and shelat (*Scaling ORAM for Secure Computation*,
  CCS 2017, eprint 2017/827). Each evaluator expands all `2^lvl` nodes and XORs all left and all right children.
  Off-path nodes are equal in both trees and cancel, so the correction word is the XOR of the two parties' aggregates
  on side `not alpha_lvl`. Doerner and shelat run that one-of-two selection in a garbled circuit; with a third
  custodian it becomes two commodity `OT`s. Each sender re-masks its candidates with a private mask before the shares
  are opened. Without that mask, the receiver could XOR the opened word with what it received and identify the
  side.
- **Leaf.** Leaf words and control-bit counts summed over all leaves also cancel off-path:
  `C_B - C_A = c_1 - c_0` and `tau_A - tau_B = t_0 - t_1 = +-1`. The leaf correction is
  `(tau_A - tau_B)(e_slot (x) beta - C_A + C_B)`. The 8-slot one-hot `e_slot` is a fixed linear map of the monomials
  of the three low bits of `alpha` (four shared products).

The alternative considered was the 3-server `DPF` of Bunn, Katz, Kushilevitz and Ostrovsky (eprint 2018/706), which
has distributed key generation built in. It was rejected because its keys are `O(sqrt N)` and use a different format,
so the evaluator and the one-hot check would have to change. With the construction above the keys are byte-identical
to the dealer's, and every evaluator-side component is reused.

The evaluators' views are their own keys plus values masked by randomness they do not hold. The helper sends exactly
one message to each evaluator and receives nothing, so its view is its own pair seeds.

Tests (`cargo test --release -p dark-nonlin --lib dpf_dkg3`):
- `dkg_keys_equal_dealer_keys`: the keys equal `vspline_deal(r_A + r_B, root_A, root_B)` byte for byte for quad256,
  exp4096, cubic64 and a depth-0 shape.
- `mask_point_and_payload_agree`: EvalFull of the two keys sums to `beta e_alpha`, with `alpha` and `r_low` read off
  the shared mask. Masks differ across runs.
- `dkg_correlation_drives_the_spline_gate`: masked opening, then `vspline_eval_share` on both keys; the outputs sum
  to the table value at `x`, for quad256 and cubic64 SiLU tables.
- `helper_sends_only`: the helper receives 0 bytes.
- `tooth_corrupt_helper_pad_breaks_only_that_gate`: one flipped OT pad from the helper changes exactly that gate's
  keys and makes its vector non-one-hot. All other gates still match the dealer's keys.

## 3. Setup cost (`validation/results/dpf_dkg3_setup.json`, `bench_dpf_dkg3`)

Measured on this Mac (`Aarch64Neon` AES). The dealer-free roles run as three threads over in-process channels, so
network latency is not included. Wall times vary by about ±30% between runs on this shared machine.

| Table | Dealer keygen | Dealer bytes (offline) | Dealer-free wall | Helper bytes (offline, input-independent) | Evaluator bytes | Evaluator rounds per batch | Online EvalFull per evaluator |
|---|---:|---:|---:|---:|---:|---:|---:|
| quad256 (`k = 8`, `F = 14`) | `0.9 us` | `552 B` | `24–29 us` | `1312 B` | `1611 B` | `17` | `3.8 us` |
| exp4096 (`k = 12`, `F = 10`) | `1.1–5.8 us` | `680 B` | `163–231 us` | `1408 B` | `2012 B` | `25` | `62–70 us` |

The helper's own work is about `5.8 us` per gate. The evaluators wait for its single message, so wall time is the
helper's time plus about `18 us` of evaluator work per quad256 gate.

The online cost per token does not change: the keys and masks are bitwise the same, so the gate, the one-hot check and
their traffic are identical. The setup is input-independent and can run as preprocessing.

### Full layer, three OS processes (`validation/results/bonsai27b_3proc_dealer_free.json`)

`bonsai27b_full_layer0_3proc --mode a --threads 2 [--dealer-free]`, 48 real tokens, the same build, back-to-back
runs:

| | Rotating dealer | Dealer-free |
|---|---:|---:|
| `cos(y, f64 reference)` | `0.9999986` | `0.9999986` |
| Wall | `24.1 s` | `56.8 s` |
| Correlation generation (`dkg_ms`, inline in the spline calls) | in `online_ms` | `34.4 s` (`20.4 us` per gate, `1,684,704` gates) |
| Online time excluding generation | `23.7 s` | `22.1 s` |
| Online bytes per token (all custodians) | `17.20 MB` | `17.20 MB` (identical) |
| Online rounds | identical | identical |
| Offline bytes per token (all custodians) | `35.0 MB` | `118.6 MB` (`3.4x`) |

The online cost per token is unchanged, as section 2 predicts. What changes is the input-independent setup: about
3.4× the offline bytes, plus `34 s` of generation per 48 tokens. Generation currently runs inline in every spline
call. Hoisting it into a preprocessing phase would take it off the latency path without changing its total cost.

## 4. Worst-case decryption noise (`lean/Hfhss/ThreeCustodianNoise.lean`)

The joint rounding `JointRoundParams::round_entry` is modelled in two exact steps. Both are proved for every dealer
pad:
- `unwrap_exact`: the `Z_Q -> Z` unwrap is exact on `[0, h)`.
- `lowstep_exact`: the masked low-part step is exact when the top bit of `X mod Delta` is clear.

`worstcase_correct` composes them with `|sum e_k w_k| <= K E W`.

**Result at the parameters the path runs (`Q_PT6`, `Delta = 2^20`, three custodians so `|e| <= 3`, INT8 weights):**
- Decryption is worst-case correct for every `K <= 688`, every message in `[DEC_MSG_MIN, DEC_MSG_MAX]` and every
  dealer pad (`pt6_3c_worstcase_correct`).
- `K = 689` breaks the side condition (`tooth_pt6_3c_side_condition_k689`). An admissible noise vector of length
  `689` makes the all-zero pad round message `0` to `-1` (`tooth_pt6_3c_k689_counterexample`).
- So at the qwen35 widths `K = 1024` (gate, up) and `K = 3584` (down) the shipped path is **not** worst-case
  correct (`tooth_pt6_3c_side_condition_qwen35`). It stays protected by the Hoeffding guard
  `assert_dec_noise_budget` (`<= 2^-64` per call).

Worst-case parameters that do cover those widths, proved with centred windows that are tight:

| `Delta` | Largest `K` | Message window |
|---|---:|---|
| `2^20` (shipped) | `688` | `[-40,000,000, 43,497,988]` |
| `2^21` | `1376` | `[-20,874,497, 20,874,497]` |
| `2^23` | `5504` | `[-5,218,624, 5,218,624]` |

Switching to them would shrink the message window by 2× (gate/up) and 8× (down). No runtime range proof enforces the
message bound today, so the switch is not made here.

Rust side (`cargo test -p dark-pouw --lib worstcase_noise_tests`): `dec_worstcase_max_k` and the windows are pinned to
the Lean constants. The real `round_entry` with noise `+-3 * 127 * K` rounds exactly for 256 dealer pads at each
bound. One term past each bound, the pads that land in the overshoot window round wrong for both signs, at the
predicted rate `over / (Delta / 2)`.

## 5. Open

- `--dealer-free` is opt-in. Generation runs inline per spline call; it is not yet hoisted into a separate
  preprocessing phase. The malicious-custodian suite runs only in dealer mode. Its spline tamper class acts on dealt
  keys, and in dealer-free mode a deviating helper corrupts commodity randomness instead, which this lane has not
  added as a suite class. The spline mask is not MAC'd in either mode: the committed malicious design re-authenticates
  spline outputs and leaves ring-side internals unchecked.
- One-hot check tuples, unwrap pads and Beaver correlations are still helper-dealt (section 1).
- The qwen35 e2e is single-process with `DealerPrg` correlations.
- The worst-case noise bound does not hold at the shipped `Delta`. Making it hold needs `Delta = 2^21 / 2^23` plus an
  enforced message range.
- DKG speed: the helper's message is sent in one piece, so the evaluators idle until it arrives. Streaming it per
  chunk, and removing per-gate allocations in the level loop, are the obvious next steps.
