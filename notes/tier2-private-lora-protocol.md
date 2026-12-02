# Tier 2: private LoRA adapters at inference time

This note covers who holds which keys, how an encrypted adapter is installed and used, how outputs come back, how Tier 2 composes with the 3-custodian Tier-1 path and with `Settled<T>`, and what the measurements say about when it pays. The kernel is C127 `ct x ct` (`crates/dark-pouw/src/c127_ctct_lora.rs`, `notes/c127-ctct-private-lora.md`).

What runs today:
- `crates/dark-pouw/src/bin/qwen35_private_lora_generate.rs`: greedy generation with `Qwen3.5-0.8B-Base`, with a client's INT8 rank-32 adapter on `layers.12.mlp.down_proj` evaluated under C127. Results in `validation/results/qwen35_private_lora_generate.json`.
- `crates/dark-pouw/src/bin/c127_ctct_lora_e2e.rs`: the kernel alone, at chosen shapes.

## 1. Parties, keys and objects

| | Holds | Learns |
|---|---|---|
| Key holder `C` | C127 secret key `s` (ternary, `N = 9,216`), one per plaintext prime `t in {2,096,009, 2,091,437}` | the decrypted outputs |
| Server `S` | evaluation keys (`evk`), `ct(A)`, `ct(B)`, the public base model | ciphertexts only |
| Adapter owner | `A` (`K x r`), `B` (`r x N`), INT8 with public scales | — |

In variant 1 below, the adapter owner and `C` are the same party.

**Evaluation keys**, per plaintext prime, seeded `a`:
- `s_X s_Z` (one `R2` key, 198 MB).
- `s_Z`: one `R2` key (198 MB, `HybridR2`), or 47 `R`-sized orbit keys (18 MB, `GaloisBsgs`).
- The trace keys `sigma^{9,3,6,1,2}` (1.9 MB).

Over both primes that is 797 MB (`HybridR2`) or 437 MB (`GaloisBsgs`). The keys depend only on `s`, so one set serves every adapter and every layer of one key holder.

**Install.** `C` encrypts `A` (`K_1 = ceil(K / 18)` `R`-ciphertexts) and `B` (`r` `R`-ciphertexts) under `s`, once per plaintext prime. It uploads `evk` and `ct(A), ct(B)`.
- Measured on `down_proj` of `Qwen3.5-0.8B` (`K = 3,584`, `N = 1,024`, `r = 32`), both primes: 59.9 MB of adapter ciphertext and 797 MB of keys.
- Key generation plus adapter encryption took 0.91 s on a 12-thread laptop.

**Per call** (one adapted projection, `T <= 512` rows):
1. `C` quantizes the rows of the projection input to INT8 with a per-row scale.
2. `C` encrypts them (`ct(X)`: `K_1` `R`-ciphertexts, seeded `a`, 25.8 MB per prime at `K = 3,584`).
3. `S` runs `lora_forward`: stage-1 tensor, rank-`r` relinearization, trace over `W`, stage-2 tensor, relinearization fused with `ModDown` to `q_0`, then the switch to `q_out`.
4. `S` returns `OutCt::to_wire`: two components modulo the 38-bit `q_out`, bit-packed, 44.8 MB per prime.
5. `C` checks the wire format (`from_wire` rejects a wrong length, a non-canonical coefficient and nonzero padding), decrypts both primes, combines them by CRT, and dequantizes.

The result is exactly `X_q A B` over the integers while `|X_q A B| < t_0 t_1 / 2 = 2^40.98`. INT8 at `K = 3,584`, `r = 32` needs `2^36.7`. The worst-case noise of every stage, including the output after the switch (`2^36.9 < q_out / 2`), is checked by `check_noise` on every call. The exact integer chain is checked in `lean/Hfhss/C127OutputSwitch.lean`.

**Why two output steps.** The switch to `q_out` runs after the `ModDown` to `q_0`. Its rounding (`t / 2 (1 + n gamma_W) = 2^36.9`) is the floor, so a 38-bit `q_out` is the smallest prime modulus that decrypts in the worst case (`rejects_c127_out_smaller_prime_fails`). It cuts the download from 66.1 to 44.8 MB per prime, against 264 MB for the four-component tensor modulo `Q`.

## 2. Threat model

**Confidentiality against `S`.** `S` sees RLWE ciphertexts and evaluation keys at dimension `9,216`, largest modulus `Q P` of 162 bits. The core-SVP estimate is 167.6 bits classical (`spikes/c127_ctct_lwe_estimate.py`). This rests on two assumptions:
- Circular security of the relinearization keys, which encrypt `s_X s_Z` and Galois conjugates of `s` under `s`. This is the standard assumption of every relinearizing scheme.
- `C` never reveals to `S` whether a decryption succeeded or how it was used. A key holder that reacts to malformed outputs gives `S` a decryption oracle. The reaction-oracle controls in `lean/Hfhss/DarkPouw.lean` are about this class of attack.

**No integrity.** `S` can return any ciphertext. In `qwen35_private_lora_generate` a changed output coefficient, a wrong key and a tampered `ct(A)` each change the decrypted result, and the binary notices only because it compares against the plaintext product. A deployed `C` has no plaintext product to compare against. Section 4 describes the check that would close this; it is not built.

**Base-model activations.** Variant 1 hides nothing about the base forward pass from `S`, because `S` does not run it. Variant 2 hides it under Tier-1's assumptions.

## 3. Deployments

### Variant 1: single key holder, base model at the client (what the binary runs)

`C` holds `s`, the adapter and the activations. It runs the public base model itself and sends `S` only the adapter projections.

As a product this is pointless. Applying the adapter in the clear costs the client under 20 ms per `T = 512` block (17.6 ms measured on the build box at `K = N = 5,120`). The encrypted call costs `S` about 2.2 s and moves 141 MB. It is a measurement harness for the kernel inside a real generation loop, and it shows:
- C127 reproduces the plaintext-adapter model's tokens on 18 of 18 greedy steps (logit cosine at least 0.99995).
- The adapter changes the generation (the base model agrees on 2 of 9 steps per prompt).
- The per-call cost does not depend on the number of rows (table in section 5).

It becomes a product only when the adapter owner is not the activation owner. Example: a vendor licenses an adapter without revealing it, the user's prompt must stay private, and the server is a third party. Then two key holders are needed, and the next variant is the natural shape.

### Variant 2: composed with Tier 1 (three custodians)

The base forward pass runs in 3-custodian MPC, as in `bonsai27b_full_layer0_3proc` (activations additively shared over `Fp61`, at most one malicious custodian, abort). Per adapted projection the custodians hold shares of `X`. There are two ways to bring in C127.

**2a: the client keeps `s`.** The custodians convert their `Fp61` shares to shares modulo `t` (a masked open with a wrap correction, like the existing `fp61_to_z128_3pc`). Each custodian encrypts its share; `ct(X) = sum_p ct(X_p)` by additivity. `S` (or any custodian) evaluates. `C` decrypts and re-shares `Y` into the MPC. Costs and gaps:
- One client round trip per adapted projection per token.
- Encryption by custodians needs a C127 public key. The scheme is secret-key today (`b = -a s + t e + m`); an RLWE public key adds one noise term per encryption and is not implemented.
- The re-shared `Y` must be authenticated (`auth3`), so a malicious client can only inject what it could inject as an input anyway.

**2b: `s` shared among the custodians.** Distributed decryption to `Fp61` shares exists for Tier-1's subring scheme. Here it would remove the client from the loop. But the relinearization keys encrypt `s_X s_Z` and Galois conjugates of `s`, so generating them from shares of `s` needs a multiparty key-generation protocol for products of secrets. That protocol is not implemented and is the hard part.

In both forms **the custodians already hold shares of `X`**, so they can compute `X A B` with shared `A`, `B` directly: secret-times-secret Beaver matrix products (`matmul_pair`, authenticated and sacrificed). Section 5 compares that with C127 at the same shapes. If 3PC is cheaper, which the rough count suggests, Variant 2 should not use C127 at all.

### Variant 3: one untrusted server, no non-colluding parties

This is the setting where FHE is the only option. The base model would have to run under FHE too, including RMSNorm, SiLU, softmax and the Gated-DeltaNet recurrence. BGV without bootstrapping has no budget for that: after one `ct x ct x ct` adapter evaluation the output needs `2^36.9` of a 38-bit modulus. Nothing in this repository evaluates a nonlinear layer homomorphically. Variant 3 is out of reach of this construction.

## 4. Composition with `Settled<T>` (design, not built)

`Settled<T>` binds a claimed exact relation, such as an integer GEMM, to a public check (range check plus Freivalds modulo `p61` and `M61`).

On Tier 1 the weights are public, so the relation `X_ct W = Y_ct` is checked on ciphertext data. On Tier 2 every server step is a public deterministic function of public data: `ct(X)`, `ct(A)`, `ct(B)` and `evk` reveal nothing without `s`. So a verifier holding no secret can check `S`'s work:
- The two tensor stages are modular GEMMs per `(prime, slot)` (`mod_gemm_abt`), so a Freivalds probe checks each one in `O(n K_1)` instead of `O(n^2 K_1)`.
- The key-switch inner products are pointwise products with public keys and are cheap to recompute. The `ModUp` / `ModDown` steps are NTTs and cost as much to recompute as to compute.
- A verifier that recomputes the relinearizations does about two-thirds of the server's work. A cheaper check needs the NTT steps proved; nothing here does that.

This would close the integrity gap of section 2 with no secret held by the verifier. It is not implemented.

## 5. Measurements

### 5.1 Inside a generation loop (`qwen35_private_lora_generate`, local)

12-thread laptop under other load, `HybridR2`, adapter on `layers.12.mlp.down_proj`, `r = 32`. All costs per generated token and per adapted projection, both primes.

| | prefill step (5 or 12 rows) | decode step (1 row) |
|---|---:|---:|
| server `lora_forward` | 2.1–2.2 s | 2.3–2.5 s |
| client quantize + encrypt | 41–45 ms | 50–76 ms |
| client decrypt + CRT | 0.61 s | 0.56–1.1 s |
| upload `ct(X)` | 51.6 MB | 51.6 MB |
| download | 89.7 MB | 89.7 MB |
| exact mismatches | 0 | 0 |

### 5.2 C127 against 3PC, same machine

Both sides were measured on the same shared 12-core laptop, one run each, under heavy unrelated load (load average 27 to 58). Read the times as order-of-magnitude.

- **3PC**: `bonsai27b_full_layer0_3proc --lora-bench`, `validation/results/lora_3pc_bench.json`.
  - Three custodian processes, 2 threads each, Unix sockets, so the network adds 5 peer rounds times the RTT, not included.
  - `X`, `A`, `B` all secret, authenticated (MACs, sacrificed Beaver matrix triples), at most one malicious custodian, abort.
  - Online time includes the dealer's triple generation.
- **C127**: `c127_ctct_lora_e2e --relin hybrid`, 12 threads, one server, no non-collusion assumption. Server time over both primes; client encrypt plus decrypt is about 0.8 s more. Bytes are upload plus download.

Every run was exact: 0 mismatches on both sides.

| shape | `T` | 3PC online | 3PC bytes, all custodians (online + offline) | C127 server | C127 bytes |
|---|---:|---:|---:|---:|---:|
| `Qwen3.5-0.8B` `down_proj` (`K = 3,584`, `r = 32`, `N = 1,024`) | 1 | 0.13 s | 8.5 + 1.2 MB | 3.5 s | 141 MB |
| | 16 | 0.11 s | 12.4 + 2.0 MB | — | 141 MB |
| | 128 | 0.40 s | 41.4 + 8.1 MB | — | 141 MB |
| | 512 | 1.29 s | 140.9 + 29.0 MB | 3.3 s | 141 MB |
| `Bonsai 27B` `down_proj` (`K = 17,408`, `r = 32`, `N = 5,120`) | 1 | 0.12 s | 41.6 + 6.0 MB | 6.1 s | 339 MB |
| | 512 | 5.68 s | 682.6 + 140.5 MB | 5.8 s | 339 MB |

What this says:
- **Decode (`T = 1`): 3PC wins by about 25–50x in time and 3–15x in bytes.** C127's cost does not depend on `T`, so it is paid in full for one row.
- **Time:** C127 never wins at these shapes. At the `Bonsai` shape and `T = 512` the two are level, but the 3PC product is a serial triple loop per head (`matmul_pair`, no blocking, no threads inside one product), while C127 runs blocked, multithreaded GEMMs. The time crossover is an artifact of the 3PC implementation, not of the protocols.
- **Bytes:** 3PC traffic grows linearly in `T` (the `T x K` openings of the masked `X` and of the sacrifice mask, sent by both pair holders); C127 is flat.
  - At the `Qwen` shape the two meet near `T = 512` (170 MB against 141 MB).
  - At the `Bonsai` shape 3PC sends 823 MB against C127's 339 MB at `T = 512`; linear interpolation of the two measured points puts the crossover near `T = 200`.
  - Bytes are the one axis where C127 beats 3PC: wide `K`, at least a few hundred rows per call.
- **Trust:** 3PC needs three custodians with at most one malicious. C127 needs one server and gives no integrity. These are different products; the cost comparison matters only where both trust models are acceptable.

So, for the question "at what model size, rank and batch does C127 beat 3PC":
- On time, nowhere in the measured range.
- On bytes, from about `T = 200` rows per call at `K = 17,408` and about `T = 500` at `K = 3,584`. `r` barely matters to C127 (next table) and is linear for 3PC.
- In the batch-1 decode regime that matters for interactive use, 3PC is far ahead.

**Fusing adapters that share an input** (one C127 call with concatenated `A` and block-diagonal `B`), measured the same way:

| `K = 1,024`, `T = 512` | `r` | `N` | C127 server, per prime | download |
|---|---:|---:|---:|---:|
| one adapter (`up_proj`-sized) | 32 | 3,584 | 1.73 / 1.76 s | 44.8 MB |
| two fused (`gate + up`) | 64 | 7,168 | 1.55 / 2.17 s | 44.8 MB |

Two adapters cost one call. Only the trace and stage 2 grow with `r`.

**Reference machine (32-core EPYC, `79c528c`, C127 only; `validation/results/c127_shape_sweep_epyc.json`).** Server time per call over both primes, all exact:

| shape | `T = 1` | `T = 16` | `T = 512` |
|---|---:|---:|---:|
| `K = 3,584`, `N = 1,024` | 6.09 s | 6.12 s | 7.06 s |
| `K = 17,408`, `N = 5,120` | 7.89 s | — | 7.64 s |
| `K = N = 5,120` | — | — | 6.13 s |

The cost is flat in `T`. On this box the stage-1 GEMM at `K = 17,408` (1.0–1.1 s per prime) is level with each relinearization (1.1–1.3 s). The EPYC is slower than the laptop per call because it is memory-bound on the `R2` passes (`notes/c127-ctct-private-lora.md`). The 3PC benchmark has not been run on this machine.

## 6. What breaks at scale

Per-call fixed cost. The cost of a C127 call is set by its two `R2` relinearizations (4.7 M points per prime). It does not depend on `T` (up to 512) or `r` (up to 512). It grows with `K` only through the stage-1 GEMM and the upload. So:

| | |
|---|---|
| decode, one sequence | pays the full call per token per adapted projection |
| LoRA on every projection of every layer (`Qwen3.5-0.8B`: 24 layers x 7 projections) | 168 calls per token: about 6 minutes of server time and 24 GB of traffic per token at the measured rate; adapter ciphertexts about 10 GB |
| keys | 797 MB per key holder (`HybridR2`), independent of adapters and layers |
| noise across layers | none: every call starts from a fresh `ct(X)` encrypted by the key holder, at the price of one key-holder round trip per call |

The product-level bottleneck is therefore the per-call fixed cost times the number of calls. It is not the kernel's internal phases. There are two ways to attack it with the existing kernel:
- **Batching rows.** Rows from up to 512 concurrent sequences of one key holder fill the `X^x` positions at no extra cost.
- **Fusing projections that share an input.** `q, k, v, z` (or GDN `qkv, z, a, b`) share one input, and `gate, up` share another. Concatenating their `A`s (`r_total <= 512`) and placing their `B`s block-diagonally (`N_total <= 18 n = 9,216` per call) evaluates them in one call. That turns 7 calls per layer into 4.

Neither lever changes the comparison with 3PC at decode, where 3PC is 25 to 50 times cheaper (section 5.2). For the encrypted path, the next bottleneck at the `Bonsai` shape is the stage-1 GEMM: 1.55 s per prime at `K = 17,408`, against 0.5 s for relinearization. It scales with `K` and is the phase a GPU port should take first.
