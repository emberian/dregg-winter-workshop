# Encrypted `ct x ct` over `C_127^(7)` and a private rank-32 LoRA adapter

`crates/dark-pouw/src/c127_ctct_lora.rs` implements, end to end, the Gentry–Lee style `ct x ct` matrix product that `paper2` analyses over the Gaussian-period subring `O_W = C_127^(7)` (`deg_W = 18`): key generation, encryption of both operands, the four trace contractions, hybrid key switching (`Switch_big`), a Galois trace over `W`, a second `ct x ct` product, and decryption. The test `ct_x_ct_tensor_relin_trace_and_lora_are_exact` and the binary `c127_ctct_lora_e2e` check the result against the integer product. Results: `validation/results/c127_ctct_lora.json`.

## Construction

- **Ring.** `R = Z[X, W] / (X^n + 1, O_W)`, dimension `N = 18 n`.
  - In the evaluation domain, per RNS prime, an element is `18` `W`-slots times a negacyclic NTT over `X`.
  - The slot matrix is `omega_{(l + w) mod 18}`, with `omega_k = sum_{h in <2>} zeta^(3^k h)`.
  - Tensor products live in `R2 = Z[X, Z, W] / (X^n + 1, Z^n + 1, O_W)`.
- **Operands.** A matrix operand is a vector of `R`-ciphertexts indexed by the contraction index. The secret sits in the row variable (left operand, `s_X`) or the column variable (right operand, `s_Z`).
  - `(b_u + a_u s_X) ⊛ (b_v + a_v s_Z) = c_0 + c_1 s_X + c_2 s_Z + c_3 s_X s_Z`, with `f ⊛ g = sum_k f_k(X) g_k(Z)`.
  - In the evaluation domain this is one `(2n x K) * (K x 2n)` modular GEMM per `(prime, slot)`, computed with lazy `u128` accumulation and one Montgomery reduction per 512 terms.
- **Relinearization.** Hybrid key switching uses RNS digits and one special prime `P`, with keys for `s_Z` and `s_X s_Z` over `R2`.
  - `ModDown` subtracts `delta = t [u t^{-1}]_P`, so the plaintext modulo `t` is unchanged.
  - Both inner products share one `ModDown`.
- **Trace over `W`.** `sigma: zeta -> zeta^3` rotates the slots, and `Tr = (1 + s^9)(1 + s^3 + s^6)(1 + s + s^2)`.
  - Each factor is one hoisted pass: the digits of `d_1` are decomposed once, rotated for each automorphism, and summed before a single `ModDown`.
  - The keys are `R`-sized (`sigma^{9,3,6,1,2}`).
- **LoRA layout** (`X: T x K`, `A: K x r`, `B: r x N_out`).
  - `K` is split into 18 slot blocks of `K_1 = ceil(K / 18)`. Stage 1 produces per-slot partials `X_l A_l`.
  - Relinearization plus the trace replicate `X A` into every slot. Its first `r` `Z`-coefficients are reinterpreted as `r` left-operand ciphertexts.
  - `ct(B)` puts output column `l n + z` at slot `l`, `Z^z`, so stage 2 is one product with rank-`r` contraction.
- **Exactness.** The scheme is BGV with two plaintext primes `t = 2,096,009` and `2,091,437` (both `= 1 mod 127`, so all 18 slots split), combined by CRT. That is exact while `|X A B| < t_0 t_1 / 2 = 2^40.98`; INT8 at `K = 5120`, `r = 32` needs `2^38.3`.
  - `lora_noise_bound_log2` computes a worst-case `l_inf` bound per stage from the exact normal-basis expansion `gamma_W` (computed from the Gaussian-period multiplication table).
  - `lora_forward` asserts that the final bound is below `Q / 2`.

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
- AMD Ryzen AI 9 HX PRO 370 (24 threads, 20 used under a build cgroup), `rustc 1.98` nightly.
- One run, with OS-entropy seeds.
- Result: **all 2,621,440 outputs exact**.

| per plaintext prime | ms |
|---|---|
| keygen (secret, 2 `R2` keys, 5 `R` keys) | 771 / 709 |
| encrypt adapter `A`, `B` (once per adapter) | 267 / 335 |
| encrypt `X` | 264 / 283 |
| stage 1: four traces, `18 x 2` GEMMs of `1024 x 285 x 1024` | 896 / 893 |
| relinearize (one hoisted `Switch_big`) | 1,031 / 1,046 |
| trace over `W` (three hoisted passes) | 2,371 / 2,364 |
| extract `r = 32` left operands | 63 / 66 |
| stage 2: four traces, rank 32 | 177 / 182 |
| **server total** | **4,538 / 4,551** |
| client decrypt of the 4-component output | 351 / 375 |

| log2 of the largest decrypted integer | stage 1 | relin | trace | output |
|---|---|---|---|---|
| measured | 52.5 | 52.5 | 56.5 | 80.0 |
| worst-case bound | 59.2 | 59.2 | 63.4 | 97.9 |

`Q / 2 = 2^107`, so the worst case leaves 9 bits of margin and the measured value leaves 27.

| per plaintext prime | bytes |
|---|---|
| `ct(X)` upload (seeded `a`, `T = 512` tokens) | 36,771,872 |
| encrypted adapter `ct(A) + ct(B)` (seeded) | 40,900,672 |
| key-switching keys (seeded `a`) | 398,297,312 |
| output tensor download (4 components, not relinearized) | 264,241,152 |

Key switching was profiled on the same machine. Two changes took the server time from 8.9 s to 4.5 s per prime:
- a Harvey/Shoup lazy NTT, bit-identical to the reference one;
- hoisted digit decomposition with shared `ModDown`.

Key switching is still `3.4 s` of the `4.5 s`. Each `R2` transform (slot matrix plus two NTT passes over `4.7 M` points) costs `~50 ms`, and the stage-1 GEMM is `0.9 s`.

## What this says about the private-LoRA "sweet spot"

On the same machine, the cleartext frozen projection `X W_pub` (`512 x 5120 x 5120`, INT8) takes `331 ms`. The cleartext LoRA takes `20 ms`.

The encrypted LoRA costs `9.1 s` of server time over both plaintext primes. That is `27x` the cleartext base projection, not a small add-on to it. The rank-32 adapter is `1.25%` of the base FLOPs, but the encrypted cost does not scale with FLOPs here. It is set by the ring:
- `R2` has `4.7 M` points per prime;
- stage 1 uses `32` of `512` `Z`-coefficients;
- the trace and relinearization key switches touch every point, whatever `r` is.

The traffic is also heavy: `37 MB` up and `264 MB` down per prime for `2.6 MB` of INT8 activations. The adapter costs `41 MB` once per prime, versus `328 KB` in the clear.

The construction is therefore a correct, exact, 128-bit-plus `ct x ct` pipeline. As benchmarked, though, it is not cheaper than running the base projection in the clear.

## Not done

- **Output size.** The output is downloaded as a 4-component tensor. A final relinearization plus modulus switching to one prime would cut it about 4x; neither is implemented.
- **Threat model.** One key holder owns `X`, `A` and `B`. Nothing here is threshold or custodian-shared.
- **Batching limit.** `T <= n = 512` tokens per ciphertext; larger batches need more ciphertexts.
- **Base projection.** `X W_pub` is not computed under this scheme. The repository's `ct x pt` paths (`subring_ct_pt`, `compact_mlwe`) handle the public projection.
