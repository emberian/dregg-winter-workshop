# Encrypted `ct x ct` over `C_127^(7)` and a private rank-32 LoRA adapter

`crates/dark-pouw/src/c127_ctct_lora.rs` implements, end to end, the Gentry–Lee style `ct x ct` matrix product that `paper2` analyses over the Gaussian-period subring `O_W = C_127^(7)` (`deg_W = 18`): key generation, encryption of both operands, the four trace contractions, hybrid key switching (`Switch_big`), a Galois trace over `W`, a second `ct x ct` product, and decryption. The test `ct_x_ct_lora_is_exact_in_both_relin_modes` and the binary `c127_ctct_lora_e2e` check the result against the integer product. Results: `validation/results/c127_ctct_lora.json`.

## Construction

- **Ring.** `R = Z[X, W] / (X^n + 1, O_W)`, dimension `N = 18 n`.
  - In the evaluation domain, per RNS prime, an element is `18` `W`-slots times a negacyclic NTT over `X`.
  - The slot matrix is `omega_{(l + w) mod 18}`, with `omega_k = sum_{h in <2>} zeta^(3^k h)`.
  - Tensor products live in `R2 = Z[X, Z, W] / (X^n + 1, Z^n + 1, O_W)`.
- **Operands.** A matrix operand is a vector of `R`-ciphertexts indexed by the contraction index. The secret sits in the row variable (left operand, `s_X`) or the column variable (right operand, `s_Z`).
  - `(b_u + a_u s_X) ⊛ (b_v + a_v s_Z) = c_0 + c_1 s_X + c_2 s_Z + c_3 s_X s_Z`, with `f ⊛ g = sum_k f_k(X) g_k(Z)`.
  - In the evaluation domain this is one `(2n x K) * (K x 2n)` modular GEMM per `(prime, slot)`, computed with lazy `u128` accumulation and one Montgomery reduction per 512 terms.
- **Relinearization.** Hybrid key switching uses RNS digits and one special prime `P`.
  - `ModDown` subtracts `delta = T [u T^{-1}]_P`, so the plaintext modulo `T` is unchanged (`T = t`, or `t n` inside the orbit path below).
  - `c_3 s_X s_Z` uses one `R2`-sized key.
  - `c_2 s_Z` has two modes (`RelinMode`). `HybridR2` uses one `R2`-sized key. `GaloisBsgs` uses `R`-sized keys only, as follows.
- **Orbit untwist (`GaloisBsgs`).** This is the twist/untwist of eprint 2026/3066 (Theorem 5), read in the tensor ring.
  - Modulo a prime, `R2 = R_X (x) R_Z` is a product of `n` copies of `R`, one per orbit `{(alpha, alpha^g)}`, `g in (Z/2n)^* = <-1> x <5>`. On orbit `g`, `s_Z` is the Galois conjugate `sigma_g(s_X)`, and the orbit is the `R` element `c(X, X^g)`.
  - Write `g = G b`. The baby step switches `sigma_G^{-1}(p_g) sigma_b(s)` to `s`; the giant step applies `sigma_G` and switches back with the key for `sigma_G`. At `n = 512` that is 32 baby and 15 giant `R` keys.
  - Reassembling `R2` from its orbits divides by `n` modulo `Q`. Orbit keys and the baby `ModDown` therefore keep noise in `t n Z`. A test shows that orbit keys with noise in `t Z` destroy the plaintext.
  - `c_3 s_X s_Z` is not untwisted. The 3066 order (untwist to `s_X^2`, then relinearize) multiplies the untwist noise by `s_X`, a factor `n gamma_W ~ 2^17`. With exact two-prime plaintexts that leaves no margin at the output.
- **Rank-`r` relinearization.** `relinearize_extract` runs the stage-1 key-switch inner products over `R2`, keeps only the first `r` `Z`-columns of the accumulators, and runs `ModDown` on those `r` `R` elements. A test shows it is bit-identical to relinearizing all of `R2` and then extracting.
- **Trace over `W`.** `sigma: zeta -> zeta^3` rotates the slots, and `Tr = (1 + s^9)(1 + s^3 + s^6)(1 + s + s^2)`.
  - The trace runs on the `r` extracted `R`-ciphertexts, not on one `R2` ciphertext. The keys `sigma^{9,3,6,1,2}` are `R`-sized and act on each element alone. A test shows it is bit-identical to the `R2` trace followed by extraction.
  - Each factor is one hoisted pass: the digits are decomposed once, rotated for each automorphism, and summed before a single `ModDown`.
- **Output.** `relin_switch_out` relinearizes the stage-2 tensor and divides by `P q_1` in one `ModDown`, then switches `q_0 -> q_out`.
  - `q_out = 274,876,735,489` is the largest prime `= 1 mod 127 * 2048` below `2^38`.
  - The switch is BGV's: `c' = (q_out c - delta) / q_0` with `delta = t [q_out t^{-1} c]_{q_0}`. Modulo `q_out` this is `c' = -t q_0^{-1} [q_out t^{-1} c]_{q_0}`, one elementwise pass.
  - It runs on coefficients the `q_0` step already produces. That step now ends with an inverse NTT of `u_0` in place of a forward NTT of `delta`, so the server does no extra NTT.
  - The client downloads `(d_0, d_1)` modulo `q_out`, bit-packed at 38 bits per coefficient (`OutCt::to_wire`). `from_wire` rejects a wrong length, a coefficient `>= q_out` and nonzero padding. It decrypts to `q_out (q_0 q_1)^{-1} m (mod t)`.
  - Switching the 4-component tensor before relinearizing would not work: the rounding of `c_3` is multiplied by `s_X s_Z` (`n^2 gamma_W^2 t / 2 ~ 2^54`).
- **Output noise.** The switch multiplies the `q_0` noise (`<= 2^43.9`) by `q_out / q_0 = 2^-16` and adds one rounding `(delta_0 + delta_1 s) / q_0 <= t / 2 (1 + n gamma_W) = 2^36.9`.
  - The rounding term, not the `2^43.9`, sets the floor: the worst case fits when `q_out > 2^37.903`.
  - `lean/Hfhss/C127OutputSwitch.lean` checks this. `switch_decrypts` and `delta_divisible` give the algebra over any commutative ring. `c127_out_fits_q_out` evaluates the whole worst-case chain in exact naturals, rounding every division up, for both plaintext primes and both modes.
  - Its tooth `tooth_c127_out_smaller_prime_fails` shows that `256,951,699,457`, the largest such prime below the threshold, does not fit.
  - The Rust test `output_switch_exact_bound_matches_lean` evaluates the same chain in `u128`.
  - Teeth in `ct_x_ct_lora_is_exact_in_both_relin_modes`: plain rounding of `q_out c / q_0`, without the `t`-multiple, decrypts to a wrong plaintext. A changed coefficient of `d_0` or `d_1` does too, and so does a different secret key. The wire decoder rejects the three malformed encodings above.
- **LoRA layout** (`X: T x K`, `A: K x r`, `B: r x N_out`).
  - `K` is split into 18 slot blocks of `K_1 = ceil(K / 18)`. Stage 1 produces per-slot partials `X_l A_l`.
  - Relinearization plus the trace replicate `X A` into every slot. Its first `r` `Z`-coefficients are reinterpreted as `r` left-operand ciphertexts.
  - `ct(B)` puts output column `l n + z` at slot `l`, `Z^z`, so stage 2 is one product with rank-`r` contraction.
- **Exactness.** The scheme is BGV with two plaintext primes `t = 2,096,009` and `2,091,437` (both `= 1 mod 127`, so all 18 slots split), combined by CRT. That is exact while `|X A B| < t_0 t_1 / 2 = 2^40.98`; INT8 at `K = 5120`, `r = 32` needs `2^38.3`.
  - `noise_bound` computes a worst-case `l_inf` bound per stage (including the orbit path and the `q_0` output) from the exact normal-basis expansion `gamma_W`, computed from the Gaussian-period multiplication table.
  - `check_noise`, called by `lora_forward`, asserts that the stage-2 bound is below `Q / 2` and the output bound below `q_0 / 2`.

## Parameters and security

| | |
|---|---|
| `n`, `N` | `512`, `9,216` |
| data primes `q_0, q_1` | `18,014,398,506,876,929`, `18,014,398,492,311,553` (`= 1 mod 127 * 2048`) |
| special prime `P` | `18,014,398,489,710,593` |
| `log2 Q`, `log2 Q P` | `108.0`, `162.0` |
| secret / noise | uniform ternary / `CBD(1)` |
| core-SVP (`spikes/c127_ctct_lwe_estimate.py`) | `167.6` bits classical, `152.1` quantum (primal and dual, `beta = 574`) |

The script asserts at least 128 bits at `n = 512`. `n = 256` (`N = 4,608`) gives `61` bits at this modulus, so `n < 512` exists only for tests.

**Why two plaintext primes.** A single `t ~ 2^41` would put the stage-2 noise near `2^157`. That needs `Q P ~ 2^216`, and the same estimator gives only `112.7` bits for it at `N = 9,216`.

## Measured

Setup:
- Shape `T = 512`, `K = 5120`, `r = 32`, `N_out = 5120`; random INT8 `X`, `A`, `B`.
- AMD EPYC-Milan, 32 dedicated vCPU, `rustc 1.99.1`. One run per build, OS-entropy seeds.
- "Before" is commit `3e15475`, rebuilt and run on the same machine. The earlier numbers in this note were from a different machine.
- The `q_0` `ModDown` CRT loop was moved to Montgomery form after this run. Outputs are unchanged and its share of the output step is small.
- Result: **all 2,621,440 outputs exact** in both modes. `validation/results/c127_ctct_lora.json` has both runs.

| per plaintext prime, ms | before | `HybridR2` | `GaloisBsgs` |
|---|---|---|---|
| keygen | 804 / 756 | 860 / 793 | 1,263 / 1,344 |
| encrypt adapter `A`, `B` (once per adapter) | 662 / 704 | 59 / 49 | 56 / 110 |
| encrypt `X` | 594 / 667 | 47 / 47 | 46 / 65 |
| stage 1: four traces, `18 x 2` GEMMs of `1024 x 285 x 1024` | 636 / 670 | 694 / 661 | 674 / 804 |
| relinearize (before: all of `R2`; now: rank `r`) | 1,864 / 1,891 | 1,856 / 1,860 | 3,730 / 3,673 |
| trace over `W` (before: `R2`; now: `r` `R`-ciphertexts) | 4,865 / 4,933 | 384 / 361 | 371 / 585 |
| extract `r = 32` left operands | 71 / 77 | (fused) | (fused) |
| stage 2: four traces, rank 32 | 215 / 223 | 215 / 223 | 201 / 228 |
| output relinearize + switch to `q_0` | (none) | 1,907 / 1,931 | 3,669 / 3,131 |
| **server total** | **7,651 / 7,794** | **5,055 / 5,035** | **8,645 / 8,422** |
| client decrypt | 520 / 503 | 373 / 402 | 379 / 424 |

Notes on the table:
- The trace falls by `12.7x`. It now touches `r = 32` of the `512` `Z`-columns, and the same `R` keys do the work.
- Encryption is about `12x` faster for an unrelated reason. `fwd_r` on one `R` element no longer starts its own thread pool inside the per-ciphertext parallel loop.
- The rank-`r` relinearization is no faster than the full one. Its inner products still need every `Z`-coefficient of `c_2`, `c_3`, because the key switch is a negacyclic convolution in `Z`. Only the `ModDown` shrinks.
- `HybridR2` without the output step would be about `3.15 s` per prime. The step costs `1.9 s` and saves `198 MB` of download per prime.
- `GaloisBsgs` doubles the key-switch time: two `R`-sized switches per orbit, plus a gather and scatter over strided `R2` points. In exchange the `s_Z` key shrinks `11x`.

Noise, as `log2` of the largest decrypted integer:

| | stage 1 | relin | trace | stage 2 | output (mod `q_0`) |
|---|---|---|---|---|---|
| measured (`HybridR2` / `GaloisBsgs`, `t_0`) | 52.6 / 52.5 | 52.4 / 52.4 | 56.3 / 56.3 | 80.1 / 79.9 | 30.7 / 30.6 |
| worst-case bound (both modes) | 59.2 | 59.2 | 63.4 | 97.9 | 43.9 |

`Q / 2 = 2^107` and `q_0 / 2 = 2^53`. At the output the worst case leaves 9 bits and the measured value 22.

| per plaintext prime, bytes | before | `HybridR2` | `GaloisBsgs` |
|---|---|---|---|
| `ct(X)` upload (seeded `a`, `T = 512` tokens) | 36,771,872 | 36,771,872 | 36,771,872 |
| encrypted adapter `ct(A) + ct(B)` (seeded) | 40,900,672 | 40,900,672 | 40,900,672 |
| key-switching keys (seeded `a`) | 398,297,312 | 398,297,312 | **218,310,304** |
| of which `s_Z` | 198,180,896 | 198,180,896 | 18,193,888 (47 `R` keys) |
| of which `s_X s_Z` | 198,180,896 | 198,180,896 | 198,180,896 |
| output download | 264,241,152 (4 components mod `Q`) | **66,060,288** (2 mod `q_0`) | 66,060,288 |

## What this says about the private-LoRA "sweet spot"

On this machine the cleartext frozen projection `X W_pub` (`512 x 5120 x 5120`, INT8) takes `205 ms`, and the cleartext LoRA takes `20 ms`.

The encrypted LoRA now costs `10.1 s` of server time over both plaintext primes (`HybridR2`), down from `15.4 s`. That is still `49x` the cleartext base projection.

What remains is set by the ring:
- The stage-1 relinearization `ModUp` touches all `4.7 M` points of `R2` per prime, whatever `r` is.
- The output relinearization is a full `R2` key switch, which is the price of the `4x` smaller download.

Traffic per prime is `37 MB` up and `66 MB` down (was `264 MB`). The adapter costs `41 MB` once.

The construction is a correct, exact, 128-bit-plus `ct x ct` pipeline. As benchmarked, it is still not cheaper than running the base projection in the clear.

## Not done

- **`s_X s_Z` key.** It stays `R2`-sized (`198 MB`) in both modes; see the orbit-untwist item above for why. The `GaloisBsgs` total is therefore `218 MB`, not the `~20 MB` an all-`R`-key scheme would have.
- **Rectangular CCMM of 3066 (Theorems 9, 12, 13).** The rank-`r` savings here come from column restriction in the tensor ring, not from 3066's baby-step giant-step rectangular product. That product belongs to their cyclic-algebra encoding, which this scheme does not use; see the spike below.
- **Output size beyond `5.9x`.** The 38-bit `q_out` gives `5.9x` over four components modulo `Q` (`264 -> 44.8 MB` per prime). The worst-case floor is the rounding of the switch, `t / 2 (1 + n gamma_W)`, so a smaller modulus needs a smaller `t` or a shorter secret, not another switch. BGV keeps the message in the low bits, so `d_0` cannot be truncated either. The `8x` end of the target is not reached.
- **Threat model.** One key holder owns `X`, `A` and `B`. Nothing here is threshold or custodian-shared.
- **Batching limit.** `T <= n = 512` tokens per ciphertext; larger batches need more ciphertexts.
- **Base projection.** `X W_pub` is not computed under this scheme. The repository's `ct x pt` paths (`subring_ct_pt`, `compact_mlwe`) handle the public projection.

## Cyclic-algebra spike (`c127_cyclic_algebra.rs`)

This spike tests whether 3066's cyclic algebra exists over this ring at `n = 512`, and what shape it has.

**The Galois group.**
- `Gal(Q(zeta_1024) Q(eta_127) / Q) = (Z/1024)^* x C_18 = (C_2 x C_256) x (C_2 x C_9)`, which is `C_2 x C_2 x C_2304`.
- The test pins this isomorphism class. For every divisor `m` of `9,216` it counts the `m`-torsion by enumeration and compares with `C_2 x C_2 x C_2304`.
- The group is not cyclic: its exponent is `lcm(256, 18) = lcm(256, 9) = 2304`. The `C_2 x C_2304` and `C_9216` alternatives are both refuted.
- `tau = (X -> X^5, W -> sigma(W))` has order `2304`.

**The cyclic algebra.**
- Modulo `q_0`, `tau` splits the `9,216` evaluation points into 4 orbits of length 2,304. So `Lambda = (+)_t R tau^t` is `M_2304(F_q)^4` over a rank-4 fixed ring.
- At `n = 8` (`d = 36`), the following are checked against the definition `(x tau^a)(y tau^b) = x tau^a(y) tau^(a+b)`:
  - The product is composition of endomorphisms of `R`.
  - Four `d x d` matrix products (PPMM) reproduce the product exactly.
  - Listing an orbit against `tau`, or perturbing one matrix entry, is caught.
- The plaintext primes are `1 mod 127` but not `1 mod 1024`. An exact-plaintext PPMM modulo `t` would need `t = 1 mod 2n * 127`.
- No Lean lemma was written.
