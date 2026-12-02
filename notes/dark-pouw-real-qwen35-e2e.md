# Layer-0 SwiGLU MLP of `Qwen3.5-0.8B-Base` under a single-process simulation of 3-custodian MPC + `Dark-PoUW`; all other layers cleartext `f32`

## 1. Scope

This note records one run of `crates/dark-pouw/src/bin/qwen35_dark_pouw_e2e.rs` on an Intel Core i9-12900 (`22` worker threads). The binary writes the two result files this note transcribes:

- `validation/results/qwen35_dark_pouw_e2e.json`: the subring-RLWE path with the `4096`-bucket linear `DPF` `SiLU` spline (sections 3 and 4);
- `validation/results/qwen35_dark_pouw_e2e_v2.json`: the same block on the compact Matrix-LWE path with the `256`-bucket quadratic `SiLU` spline, plus a same-run copy of the first path (section 5).

What the run is: a single-process simulation of a semi-honest 3-party computation of the Layer-0 SwiGLU MLP of `Qwen3.5-0.8B-Base` on `40` real prompt tokens, in which the three linear projections (`gate`, `up`, `down`) are evaluated by an untrusted miner on lattice ciphertexts and everything else in the model (embedding, Layer-0 mixer, layers 1..23, final norm, LM head) is cleartext `f32`.

| Step | What happens |
|---|---|
| Tokenize, embed, Layer-0 mixer | Cleartext `f32`. The Layer-0 residual `h` exists in the clear in the driver. |
| Share `h` | Cleartext `h` is scaled and split into additive shares. |
| `RMSNorm` | 3PC on shares (`dark-nonlin`): `DPF` `rsqrt` spline, `Fp61` square tuples and Beaver products. |
| Rescale, encrypt | Masked rescale to `Q10`; per-custodian encryption under that custodian's key share; the bodies are summed into one ciphertext. |
| Mine `gate`, `up` | Honest miner on `9` prime planes, `r = 128`; the stacked-`H` cheater is timed on the same header as a cost proxy. |
| Settle | Public winning-tile verification and public settlement of the full product (section 2). |
| Decrypt to shares | Distributed decryption of the `6`-plane product directly to additive `Fp61` shares; no value is opened in the clear. |
| `SiLU`, Hadamard | 3PC `DPF` spline (`143,360` gates) and 3PC Beaver Hadamard in `Fp61`. |
| `down` | Rescale, encrypt, mine, settle, decrypt as above. |
| Reconstruct | The client sums the three shares of `y` into cleartext. |
| Layers 1..23, final norm, LM head | Cleartext `f32` on `h + y`. |

Trust model: three semi-honest custodians, at most one passively corrupted, with a trusted dealer. One process holds all three key shares and all correlated randomness; the 3-custodian key generation is a trusted dealer, not a distributed protocol. There are no channels and no modeled party views. No network time and no 3PC message bytes are included in any row below; the `SiLU` `DPF` key material is counted but not transmitted.

Randomness: `seed_a`, the per-custodian `seed_e_p` and the distributed-decryption dealer mask seed are drawn from operating-system randomness for every encryption, and each key carries a monotone batch counter. The custodian key shares (RLWE and compact Matrix-LWE) and the 3PC nonlinear-layer seeds are fixed for the benchmark.

## 2. Code state behind this run

Three literal bugs found in an internal audit were removed:

1. RLWE noise was expanded from the public `seed_a`. It is now drawn under `ds::NOISE` from a separate `seed_e`, which no ciphertext struct or wire encoding contains.
2. `freivalds_mod_p61_ext5` hashed only `256` strided entries of `C`. It now absorbs every limb of `C` before squeezing the probe.
3. `dark-nonlin` derived Beaver product shares linearly from the input shares (`7 * ba[0]`, `11 * bb[1]`) and scaled shares in `f64`. Triples are now independent draws, and share arithmetic is integer/`Fp61` only.

Fixed in the code this run executes:

- **Seed freshness.** On all three encryption paths (`ring_fhe.rs` Tier-2, `subring_ct_pt.rs` Tier-1, `compact_mlwe.rs`), `seed_a` and `seed_e` come from operating-system randomness and a per-key batch counter is absorbed. Previously every seed in the e2e was a byte literal and encryption was deterministic in `(sk, seed_a, seed_e)`, so reusing a seed pair was a two-time pad on the plaintext.
- **Settlement binds the decrypted value (`9`-plane path).** The verifier reconstructs each product entry `X` from the `9` planes as an exact integer, range-checks `|X| <= K * (Q_PT6 - 1)/2 * 127` (`2^63.30` at `K = 1024`, `2^65.11` at `K = 3584`, below `Q9/2 = 2^69.47`), and runs one `B61Ext5` Freivalds probe modulo `p61` and three independent `GF(M61)` probes, `M61 = 2^61 - 1`. A product that is in range and passes both checks equals `A W` over the integers, so `X mod Q_PT6`, which the custodians decrypt, is the honest phase. Error is at most `2^-183` per hash query. Previously a single mod-`p61` check let a miner submit `X + k * p61` and change the decrypted value undetected.
- **`RMSNorm` square tuples** are uniform `Fp61` shares, followed by an exact masked-open unwrap (dealer wrap bit) to `Z_{2^128}` and then `Z_{2^32}`, with no statistical slack. The previous 36-bit integer masks on a ~73-bit square gave custodian 2 every input coordinate to about `2^12` on the `Q20` scale.
- **Mask streams** come from a per-context monotone counter. Previously the `RMSNorm` context restarted its counters for each of the `40` rows, so every opening was a many-time pad across tokens.
- **MAC generation.** The dealer authenticates only dealer-random values; MACs on inputs follow by linearity, and the MAC key is private to `spdz.rs`. Previously one function held the full MAC key and the clear value.
- **Batch MAC check.** The coefficients `chi` are derived by Fiat–Shamir over the domain label, every opened value share and per-party salted `TurboSHAKE256` commitments to the MAC shares; residuals are committed and then opened. Previously the challenge was a public literal and six coordinated deltas forged it.
- **Integer masks.** Every remaining integer mask has at least `40` bits of statistical slack. The decryption `r_lo` mask is now `96` bits (`49` bits of slack; previously `2^-5.7`).
- **Winning-tile proof.** The redundant `B61Ext5` sub-tile sumcheck and the `q_sub` quotients are deleted. The proof is the `16 x 16` residue sub-tile, the two committed `16 x r` strips and their Merkle paths (CBOR v2, `5,354–5,418 B` at `r = 128`). The verifier recomputes the noised strips and the exact integer sub-tile in `O(r^2)`, so the proof is `O(r)` bytes and not succinct.

Open issues (this single-process path; the 3-process Bonsai path's status is in `notes/bonsai27b-3proc-malicious.md`):

- One process, a trusted dealer for keys and correlated randomness, no party views (above).
- `|SiLU(gate) * up| < 512` is an unchecked precondition of the Hadamard rescale here. In the 3-process Bonsai path the same kind of precondition (the input bound of every truncation, including the `SiLU(gate) * up` rescale) is range-checked at runtime (`Party::range_check`); this path does not use it.
- The message window of the distributed decryption is a constant, not a runtime range proof, here. The 3-process path's Mode B range-checks its decrypted product against its window; `Party::range_check(m + W, k)` proves `m in [-W - 2^k, 2^(k+1) - W)`, so a window is enforced up to that slack (`lean/Hfhss/VerifiedGates.lean`).
- The `DPF` keys of the in-process spline layers (the `4096`-bucket linear `v1` `SiLU` and the `RMSNorm` `rsqrt` of both paths; the `v2` quadratic `SiLU`, which uses the vector-payload spline `eval_vec_spline_layer_3pc` with the same 22-bit ring layout and `Q46` output, `crates/dark-nonlin/tests/vec_quad_silu_layout.rs`) pass the one-hot check (the key output is a unit vector `e_alpha`) and a mask-binding check (`crates/dark-nonlin/src/mask_bind.rs`, `crates/dark-nonlin/tests/mask_binding.rs`, `lean/Hfhss/MaskBinding.lean`). The first version of that check (302a43b) compared the key with a `W = omega^{-r_top}` the key dealer dealt itself, so a corrupt dealer could shift the key and `W` together; it did not close the hole. The current version computes `W` inside the MPC from the dealer's authenticated mask parts (claimed bits, square checks, a linear tie to `r_a + r_b + r_c`), checks the evaluators' `sum_i omega^i u_i` against it, and for the `v2` vector gate also binds the payload `r_low^m`. The scalar gates (both `RMSNorm` paths, `v1` `SiLU`) now evaluate their output polynomial inside the same MPC, with `r_low` from the tied bits and the MAC preprocessor's Beaver triples, and re-share the result to the evaluators through a MAC-checked opening, so the key dealer's output share is `0`; until then the key dealer dealt those `r_low` shares and triples unchecked. What remains, stated in `mask_bind.rs`: the MAC preprocessor is trusted; the key dealer can still substitute its own input share `x_c`, which is a fresh input here; and a corrupt evaluator's coefficient inputs to the scalar output are not checked against its `DPF` output (with one corruption the dealer is then honest). The scalar output shares changed with that move (reconstructed values are bit-identical on the unit-test inputs). Neither result file has been regenerated since these checks were added (the run needs the `Qwen3.5-0.8B-Base` checkpoint), and the full run has not been repeated.
- MACs cover only the spline zero-checks; `RMSNorm` squares, the Hadamard step, rescales, encryption and decryption are unauthenticated here. The 3-process Bonsai path authenticates every `Fp61` step of its block, verifies every truncation and spline (field-linear gates under two dealers), but not the Mode B conversion to `Z_Q5`, body shares and decryption shares.
- The worst-case noise bound (`tier1_6plane_rns_zero_worstcase_failure_k4096`) covers single-key encryption with `|e| <= 1` and `INT8` plaintexts. For the 3-custodian path (`|e| <= 3`), `lean/Hfhss/ThreeCustodianNoise.lean` proves the joint rounding exact for every dealer pad when `3 * 127 * K < Delta / 4`, i.e. `K <= 688` at `Delta = 2^20`, and refutes it at `K = 689` with a concrete noise vector. The gate/up (`K = 1024`) and down (`K = 3584`) projections are therefore not worst-case correct; they rely on the `2^-64` Hoeffding guard. `Delta = 2^21` / `2^23` would cover them, with message windows `+-20,874,497` / `+-5,218,624`. No range proof enforces them in this path; the 3-process path's `Party::range_check` can, with the slack above (`notes/dealer-free-3custodian.md`).
- The `GGM` tree of the `DPF` uses `TurboSHAKE128`; the mask and challenge streams use `TurboSHAKE256`.

## 3. Results: subring-RLWE path (`qwen35_dark_pouw_e2e.json`)

### 3.1 Fidelity and next-token predictions

| Prompt | Prompt text | Tokens | Cleartext top-1 | 3PC + `Dark-PoUW` top-1 | Logit cosine (`248,320` vocab) |
|---|---|---:|---|---|---:|
| `france_capital` | `"The capital of France is"` | 5 | `" Paris"` (`16.2758`) | `" Paris"` (`16.2902`) | `0.99999484` |
| `pqc_lwe` | `"In post-quantum cryptography, Learning With Errors relies on"` | 12 | `" the"` (`18.1022`) | `" the"` (`18.0979`) | `0.99999071` |
| `clinical_audit` | `"Clinical audit note: Patient troponin is elevated and ECG shows ST-segment elevation consistent with acute myocardial"` | 23 | `" inf"` (`21.5137`) | `" inf"` (`21.5265`) | `0.99999685` |

The logit cosine compares cleartext `f32` against the same cleartext model with the Layer-0 MLP output replaced by the 3PC + `Dark-PoUW` output; layers 1..23 and the head are cleartext in both.

- Layer-0 SwiGLU output (`40 x 1024`): cosine `0.99982151` against cleartext `f32`, max absolute difference `0.004795`.
- Marginal-uniformity sanity check on `40,960` miner-visible `Z_{Q_PT6}` coefficients (not evidence of IND-CPA): 256-quantile `chi^2 = 245.04` (`df = 255`), plane-0 `GF(251)` `chi^2 = 256.70` (`df = 250`).

### 3.2 Per-projection mining, settlement and decryption (`r = 128`, `9` planes)

The difficulty target `T = 45,148,868,444,817` (expected `6` winners over `2,451,456` sub-tiles per projection) was committed into `sigma` before `eta` was sampled.

| Projection | `(M, K, N)` | Nonces | Winners (hon / cheat) | Bare 6p GEMM (`ms`) | Honest 9p solve (`ms`) | Stacked-`H` cheat (`ms`) | `c_eff` | Settlement (`ms`) | 3PC decrypt (`ms`) |
|---|---|---:|---|---:|---:|---:|---:|---:|---:|
| `gate_proj` | `2432 x 1024 x 3584` | 1 | `4 / 10` | `119.10` | `457.10` | `329.83` | `1.386` | `282.76` | `516.88` |
| `up_proj` | `2432 x 1024 x 3584` | 1 | `9 / 6` | `126.43` | `451.43` | `333.02` | `1.356` | `262.75` | `513.09` |
| `down_proj` | `2432 x 3584 x 1024` | 1 | `3 / 6` | `107.25` | `456.40` | `392.10` | `1.164` | `162.29` | `137.79` |
| **Total** | `3` projections | 3 | `16 / 22` | `352.79` | `1364.93` | `1054.95` | `1.294` | `707.80` | `1167.76` |

"Settlement" is the range check plus the dual-prime (`p61`, `M61`) Freivalds check over the integer `X` reconstructed from `9` planes (section 2). The cheater's winners are counted for a zero job under the honest job's root, so they would not verify; the cheater column is a cost proxy. `c_eff` is honest / cheater wall-clock for one run. The stacked cheater is cheaper on the two wide-output projections (`1024 -> 3584`, `c_eff` `1.36–1.39`) than on `down_proj` (`3584 -> 1024`, `1.16`), where its `E_L G_l` setup grows with `K` and the honest right operand shrinks; this explanation was not measured separately.

**Weight binding (added later).** The stacked-`H` cheater above mines its own zero job, which is what made its winners invalid here, since they were counted under the honest job's root. With the weight registry (`weight_binding.rs`), a winning proof must open its `B` strip against the registered weight, and every `128 x 128` block of that weight must have rank at least 120. Under that rule the cheater's proofs fail, so the `c_eff` values in this note are measurements on unbound jobs, not ticket-rate advantages. The honest column here also formed `B'` and denoised on every nonce. See `notes/stacked-cheater-weight-binding.md` for the binding, its tests and the per-nonce operation counts; its idle-box timing is not yet measured.

### 3.3 Stage ledger (Layer-0 SwiGLU, `40` tokens)

| Stage | Wall-clock (`ms`) | Share | Wire / key material |
|---|---:|---:|---|
| 3PC `RMSNorm` (`40 x 1024`, `DPF` `rsqrt` spline) | `49.64` | `0.28%` | `18,240 B` `DPF` keys |
| 3PC `SiLU` (`143,360` `DPF` spline gates, MAC on the spline zero-checks) | `12,819.03` | `71.35%` | `65,372,160 B` (`62.34 MiB`) `DPF` keys, `456 B` per gate |
| 3PC `Fp61` Beaver Hadamard `SiLU(gate) * up` | `42.44` | `0.24%` | dealer-generated triples |
| 3PC masked rescale (`Q40/Q48 -> Q10`, `gate -> Z_{2^32}`) | `53.93` | `0.30%` | |
| Encryption under the three key shares | `331.82` | `1.85%` | `1,106,000 B` upload; `0 B` weights |
| Miner `seed_a` expansion (`9` planes) | `385.68` | `2.15%` | one `32 B` `seed_a` per encryption |
| Miner strip Merkle commitment | `121.92` | `0.68%` | `3 x 32 B` roots |
| Miner `GL_128(GF(p_t))` noise expansion | `516.33` | `2.87%` | header-seeded |
| Miner fused tiled `INT8` GEMM + `TurboSHAKE256` tickets | `418.26` | `2.33%` | `7,354,368` sub-tiles |
| Miner skinny denoising (`4 n^2 r`) | `430.34` | `2.40%` | |
| Winning-tile proof generation | `3.67` | `0.02%` | `16,060 B` flat / `16,127 B` dCBOR (3 proofs) |
| Public winning-tile verification | `3.61` | `0.02%` | `0.90–1.59 ms` per projection |
| Public `9`-plane integer reconstruction (Garner CRT) | `913.83` | `5.09%` | `119,537,664 B` (`114.0 MiB`) `6`-plane `C` download |
| Public range check + dual-prime Freivalds settlement (`0` secret-key calls) | `707.80` | `3.94%` | absorbs all of `C` |
| 3PC distributed decryption to shares | `1,167.76` | `6.50%` | returns additive shares; nothing opened in clear in the simulation |
| **Layer-0 SwiGLU stage total (compute only, single process)** | **`17,966.08`** | `100%` | `1,106,000 B` up / `119,537,664 B` down |

The total is the sum of the stages of one MLP block. It excludes checkpoint load, the cleartext layers and any network time. Mining (`1.36 s`, `7.6%`) is about a tenth of the 3PC `SiLU` cost (`12.82 s`, `71.4%`) on this path. Distributed decryption (`1.17 s`) is `3.3x` the bare `6`-plane GEMM (`0.35 s`).

### 3.4 Settlement soundness

Freivalds error per probe is at most `1/p` for a probe uniform over a prime field (`[Mechanized]` `public_freivalds_sound_ratProb`). For the `GF(p61^5)` probe and the three `GF(M61)` probes the standard argument gives the `2^-183` per-hash-query bound above; that step is not mechanized, and with the probes derived by Fiat–Shamir the random-oracle bound scales with the number of hash queries the prover makes.

## 4. Wire framing: RFC 8949 `dCBOR` (`cbor.rs`) vs flat binary (`flat_wire.rs`)

| Payload | `dCBOR` bytes | `dCBOR` enc / dec (`us`) | Flat LE bytes | Flat LE enc / dec (`us`) |
|---|---:|---:|---:|---:|
| `WinningTileProof` (`r = 128`, `gate_proj`) | `5,355 B` | `9.13 / 5.19` | `5,332 B` | `0.53 / 0.66` |
| `SeededPt6ActCt` (`40 x 1024`, `u48` body) | `368,694 B` | `442.01 / 567.30` | `245,812 B` | `26.93 / 33.78` |

## 5. Compact Matrix-LWE path (`qwen35_dark_pouw_e2e_v2.json`)

`compact_mlwe.rs` encrypts the `T = 40` activation rows as `B = A S + Delta X + E mod Q_PT6`, with `A in Z_{Q_PT6}^{T x d}` expanded from `seed_a`, `d = D_LWE = 4096`, and `S = S_0 + S_1 + S_2`, each `S_p` ternary with `P(+1) = P(-1) = 1/6`. Each custodian precomputes the hint `U_p = S_p W` once per weight matrix, so the miner multiplies only the `T` body rows (padded to `128`) by `W` and returns those rows. Decryption costs `T d N` multiply-adds per custodian, i.e. `d / K = 4` (`gate`, `up`) and `1.14` (`down`) times the cleartext projection: each custodian does more arithmetic than the miner's useful product. The `SiLU` step uses the `256`-bucket quadratic spline.

Security of this parameter set: `[Modeled]` core-SVP estimate from `python3 spikes/compact_mlwe_lwe_estimate.py --n 4096` for `q = Q_PT6` (`2^47.3`), `sigma_s = 1`, `sigma_e = 0.866` and the key's sample cap of `65,536` rows: primal uSVP `beta = 972` (`283.8` bits classical), dual `beta = 970` (`283.2` bits classical, `257.1` bits quantum). The attacker's optimal sample count (`m* ~ 3,900`) is well under the cap. The same script gives `113.3` bits classical at `d = 2048` and `22.8` bits at `d = 768` (the value in an earlier version of this code); both fail 128 bits. `S` is long-lived (the hints presuppose it), so every batch encrypted under one key adds samples to the same instance; the cap bounds the attacker's sample count.

| Stage (Layer-0 SwiGLU, `40` tokens) | Subring-RLWE + `4096`-linear `SiLU` (`ms`) | Compact-MLWE + `256`-quadratic `SiLU` (`ms`) |
|---|---:|---:|
| 3PC `RMSNorm` | `49.64` | `56.16` |
| 3PC `SiLU` | `12,819.03` | `1,064.61` |
| 3PC Hadamard | `42.44` | `41.87` |
| 3PC rescale | `53.93` | `58.28` |
| Encryption | `331.82` | `95.58` |
| Miner solve (`9` planes, all projections) | `1,364.93` | `269.22` |
| `9`-plane integer reconstruction | `913.83` | `45.41` |
| Range check + dual-prime Freivalds settlement | `707.80` | `73.30` |
| 3PC distributed decryption | `1,167.76` | `420.31` |
| **Stage total (compute only, single process)** | **`17,966.08`** | **`2,214.04`** |
| Upload / miner download (bytes) | `1,106,000` / `119,537,664` | `1,106,000` / `1,966,080` |
| `SiLU` `DPF` key bytes | `65,372,160` | `47,022,080` |
| Layer-0 SwiGLU cosine vs `f32` | `0.99982151` | `0.99982207` |
| `c_eff` per projection (`gate`, `up`, `down`) | `1.39`, `1.36`, `1.16` | `1.56`, `1.64`, `0.66` |

Both columns come from the same run: the compact path is `8.11x` faster end to end, with a `12.04x` faster `SiLU` and a `60.8x` smaller miner download (`114.0 MiB` to `1.875 MiB`). The one-time hint precomputation (`1,162.27 ms`) is not in the compact total; the three custodians' hints total about `403 MB`. On the skinny `M = 128` shape the stacked cheater is faster than the honest miner on `gate` and `up` (`c_eff` `1.56–1.64`) and slower on `down` (`0.66`); these are single runs of `~90 ms` stages.

## 6. Tests

`26` release-mode tests exist (`14` in `crates/dark-nonlin/tests/dark_nonlin_suite.rs`, `12` in `crates/dark-pouw/tests/dark_pouw_suite.rs`), including `#falsifier` tests that plant the attacks behind the section 2 fixes. Run logs are not archived.
