# Exact homomorphic refresh for C127: bootstrapping with an integrated truncation

Lane `fhe-exact`. Design analysis only: nothing here is built or measured. The question is whether the client
refresh that our exact scheme needs about 71 times per decoded token (`notes/fhe-native-archs.md` section 1 and
the KBN row of section 2) can be replaced by a server-side operation, which construction does it, at what
parameters, and at what cost on our measured kernels.

Ground truth used: `notes/c127-ctct-private-lora.md` (scheme, parameters, security), `notes/gpu-fhe-rx6750xt.md`
(measured kernels), `notes/accelerator-specs-fhe-cost.md` (public device numbers),
`crates/dark-pouw/src/c127_ctct_lora.rs` (constants, encoding, key switching). Papers by eprint number:
2022/1363 (Geelen-Vercauteren, BGV/BFV bootstrapping revisited), 2024/1587 (GBFV), 2025/1104 (better GBFV
bootstrapping), 2025/888 (GBFV bootstrapping with CKKS), 2024/109 (BFV bootstrapping from CKKS), 2024/115 (BGV
bootstrapping for large `p`, null polynomials), 2026/927 (FHE on the ring of Gaussian periods), Okada-Player-Pohmann
(Galois-structure polynomial evaluation for BFV bootstrapping).

Numbers are either cited (note line, paper section/table) or marked **derived** with the derivation. The scratch
arithmetic behind the derived tables is a few lines of Python over the formulas stated here; the security figures
come from the primal-uSVP function of `spikes/compact_mlwe_lwe_estimate.py` with the sigmas of
`spikes/c127_ctct_lwe_estimate.py` (uniform ternary secret, `CBD(1)` noise, `4N` samples).

## Summary

- A client refresh does two things: it resets the noise and it shrinks the plaintext (`m -> round(m / 2^k)`).
  Bootstrapping resets noise only. The one family of constructions that also shrinks an exact integer
  plaintext exactly is BGV/BFV digit removal with a prime-power plaintext modulus `t = p^e` (Chen-Han lowest-digit
  removal, 2022/1363 section 6): removing `v` extra digits divides by `p^v` with rounding.
- C127's two-prime CRT plaintext cannot be truncated homomorphically at all (section 1). The refresh needs one
  plaintext modulus. The variant that fits the ring is `t = p^2` with `p = 1,032,193` (`= 63 * 2^14 + 1`,
  `= 64 mod 127`), which splits completely in `Z[X, W] / (X^n + 1, O_W)` for every `n <= 8192`, and whose single
  digit (`2^19.98`) is the worst-case growth of an int8 GEMM at `K = 4608`.
- One refresh is about 2,400 key switches and about `10^6` plaintext-scalar multiply-adds per 147,456 values,
  86% of the key switches and nearly all scalar work in one degree-`p` polynomial (the full-range digit). It
  consumes about 56 levels: `log2 Q ~ 3,500` bits with heuristic noise accounting, `~4,900` with the worst-case
  accounting C127 uses today. Neither fits `Q P = 2^162` at `N = 9,216`. The set that holds both at 128 bits is
  `N = 294,912` (`n = 16,384`) with the message in the index-2 subring.
- Cost per refresh ciphertext (147,456 values), derived: about 12 minutes on the RX 6750 XT (memory-capacity
  bound), 1.8 to 2.6 s on B200, 3.1 to 4.4 s on MI300X. Amortised over the KBN schedule (6.76 refresh
  ciphertexts per token with the slots full) that is 12 to 17 s per token on B200, against 10.0 s per token for
  today's client refresh at 100 Mbit/s and 50 ms RTT (6.8 s with a single plaintext modulus). This comparison is
  a cost-model result for one placement (KBN's 71 refresh points), one parameter set (`p = 1,032,193`,
  `N = 294,912`) and one link (100 Mbit/s, 50 ms). Under those assumptions the client refresh is cheaper in
  throughput on every device costed and much cheaper in latency. What would change it is listed at the end of
  section 3.
- The smallest bit-exact implementation is built: `crates/dark-pouw/src/c127_bootstrap.rs`, toy parameters
  (`n = 4`, `p = 3,049`), checked against decrypt, round, re-encrypt (section 6 gives the status).

## 1. What the refresh has to compute

The client refresh (`notes/fhe-native-archs.md` line 45) decrypts, divides by a power of two with rounding, and
re-encrypts. Two separate effects:

- **Noise.** The new ciphertext has fresh noise. Any bootstrapping gives this.
- **Magnitude.** The plaintext shrinks from up to `2^26.2` (int8 x int8 over `K = 4608`: `127 * 127 * 4608 =
  2^26.15`, derived) back to activation width. Bootstrapping does not do this: it returns the same plaintext.
  Exactness is what makes the magnitude grow without bound (each GEMM adds `8 + log2 K` bits), so a noise-only
  bootstrap would not remove a single round trip.

**The CRT pair cannot be truncated.** Each of C127's two full evaluations holds `m mod t_0` or `m mod t_1`
(`notes/c127-ctct-private-lora.md` line 43). `round(m / 2^k) mod t_i` is not a function of `m mod t_i` (two
plaintexts equal modulo `t_0` but different modulo `t_1` truncate to different values modulo `t_0`), so neither
evaluation can compute its share of the truncation alone, and they never meet except at the client. Homomorphic
truncation therefore needs one plaintext ring whose modulus covers the whole exact range.

Constructions, each judged on "exact truncation of a 40-bit integer plaintext":

| Construction | Shrinks the plaintext? | Exact? | Notes |
|---|---|---|---|
| BGV/BFV digit removal, `t = p^e` (2022/1363 sections 3 and 6; Chen-Han) | yes: removing the `e - r` noise digits plus `v` more returns `round(m / p^v)` | yes | the construction recommended below |
| GBFV, `t(x) = x^m - b` (2024/1587 section 5, 2025/1104) | no | (noise only) | its digit removal removes only the bounded noise digit (`B = 15`, 2024/1587 section 6) over `F_p` slots; no prime-power structure to remove a message digit |
| CKKS-based BFV/GBFV bootstrapping (2024/109, 2025/888) | no | (noise only) | works for any `t`, even our two primes, because it bootstraps the noise as a CKKS message; a truncation would need a step function that separates adjacent integers at the rounding boundary, which a CKKS polynomial does not do exactly |
| CKKS rescale | yes | no | `round(m / q_i)` plus noise, off by small integers; not bit-identical to the client |
| Plaintext-modulus change by reinterpretation (BFV `t -> t / 2^k`) | yes | no | leaves the low bits as noise of size up to `Delta' / 2`, which then needs a full-range cleanup |

**Truncation divides by `p^v`, not `2^k`.** Digit removal works in base `p`. A model's requantization
`round(m * scale)` is reproduced exactly as `round(m * M / p^v)` with a public integer multiplier `M` (the
"multiplier plus shift" form of integer inference, with `p^v` in place of `2^shift`), provided `|m M|` stays
inside the exact range. The bit-exact reference for tests is therefore decrypt, `round(m M / p)`, re-encrypt.

**Removing a digit also removes a digit of plaintext modulus.** Digit removal on `w in Z/p^e` returns the
quotient modulo `p^(e-v)` (2022/1363 section 6, Algorithm 2 returns `z` in `Z/p^(e-v)`). The message is only
defined modulo the computation's plaintext modulus `p^r`, so after removing one message digit the output lives
modulo `p^(r-1)`. To return to `p^r` the refresh must lift the (small) output back up. In BGV this is cheap to
set up: a ciphertext with plaintext modulus `p^(r-1)` reinterpreted with modulus `p^r` decrypts to
`y + p^(r-1) g` with `g` the old noise modulo `p` (derived: `c_0 + c_1 s = y + p^(r-1) E` read modulo `p^r`). A
polynomial that sends `y + p^(r-1) g` to `y` for `|y| <= B_y` then cleans the top digit. Its cost depends on `B_y`
(section 2), so the refresh needs a bound on its output, which int8 activations provide.

## 2. The variant that fits C127's ring

### Splitting

`R = Z[X, W] / (X^n + 1, O_W)` with `O_W` the fixed field of `H = <2>` in `(Z/127)^*` (`c127_ctct_lora.rs`,
`slot_matrices`). For an odd prime `p != 127`:

- `X^n + 1` splits into linear factors modulo `p` iff `p = 1 mod 2n`; otherwise into factors of degree
  `ord_{2n}(p)`.
- `O_W` splits completely at `p` iff `p mod 127` lies in `H = {1, 2, 4, 8, 16, 32, 64}`; the degree is the order
  of `p` in `(Z/127)^* / H`.

Digit removal acts slotwise and needs slots whose Frobenius is trivial (degree 1), or it must unpack each slot
into `d` ciphertexts (2022/1363 section 3.4, Figure 3). Consequences:

- **`p = 2` is out.** `O_W` is exactly the decomposition field of 2, so 2 splits completely in `O_W` (18
  `W`-slots), but 2 ramifies in `X^n + 1 = (X + 1)^n mod 2`. Only the constant term in `X` is Frobenius-fixed:
  18 usable values per ciphertext out of `18 n`.
- **Small odd `p` have large slot degree in this ring.** Derived by enumeration: `p = 257` has degree 36 at
  `n = 512` and 576 at `n = 8192`; the best prime below 5,000 at `n = 8192` (3,583) has degree 96.
- **Degree-1 primes.** The primes below `2^22` with `p = 1 mod 2n` and `p mod 127 in H` for every `n <= 8192` are
  `114,689 = 7 * 2^14 + 1` (`= 8 mod 127`) and `1,032,193 = 63 * 2^14 + 1` (`= 64 mod 127`), derived. None is
  `= 1 mod 2^15`; the smallest degree-1 prime at `n = 16,384` is `6,258,689` (`2^22.58`).

### Plaintext modulus

`t = p^2` with **`p = 1,032,193`**: `t = 1,065,422,389,249 = 2^39.95`, exact range `|m| < 2^38.95` (derived).
Today's CRT pair gives `2^40.98`; the INT8 LoRA case `K = 5120`, `r = 32` needs `2^38.3`
(`notes/c127-ctct-private-lora.md` line 43), so it still fits.

Why this `p` and not `114,689`: one digit of `1,032,193` is `2^19.98`, and an int8 GEMM over `K = 4608` grows
`2^26.15`, so one digit returns a worst-case GEMM output to `|y| <= 2^6.17 = 72` with `M = 1` (derived). With
`p = 114,689` one digit (`2^16.81`) leaves `2^9.3`, which grows by `2^2.4` per layer, and two digits cost a
second full-range polynomial and a `p^3` computation modulus.

`p = 64 mod 127`, not `1 mod 127`, so there is no 127th root of unity modulo `p` and `TMod` / `slot_matrices`
(which take `zeta` as a 127th root modulo `t`) do not apply. The slot map is still a ring isomorphism
`O_W / p^e = (Z / p^e)^18`, because 64 generates `H` and `O_W` is the decomposition field of `p`. This is the
Arita-Handa subring encoding that 2026/927 section 2.4 summarizes (eta-to-xi transforms, Algorithms 1 and 2, with
Hensel lifting to `p^e`). 2026/927 builds BFV on these rings but does no bootstrapping; its section 6 lists that
as future work.

### The refresh, step by step

Input: a ciphertext with plaintext modulus `p^2` encrypting `x = m M`, `|x| < p^2 / 2`, mod-switched to a bottom
modulus of two primes (`~2^108`, so `p^3 e / q` stays below 1 in step 2).

| Step | What | Plaintext modulus | Degree / map | Depth | Key switches |
|---|---|---|---|---:|---:|
| 1 | Pack 16 small ciphertexts into the refresh ring, then switch to a sparse key `s~` (sparse-secret encapsulation) | | | 0 | 2 |
| 2 | ModRaise, BFV-form inner product (2022/1363 eq. 9): `w = p x + J` | `p^3` | | 0 | 0 |
| 3 | CoeffToSlot: each coefficient of `w` (normal basis in `W`, power basis in `X`) into its own slot; slotwise trace for the index-2 packing | `p^3` | linear | 4 | ~49 |
| 4 | Remove the noise digit `J`, `|J| <= B` | `p^3 -> p^2` | Hermite, `6B + 2` | 12 | ~84 |
| 5 | `W`-decode: normal-basis coefficients to `W`-slot values (the integers the client truncates) | `p^2` | linear | 1 | ~8 |
| 6 | Lowest-digit retain `x_0 = G(x)`, then `y' = (x - x_0) / p` | `p^2 -> p` | Chen-Han `G_2`, degree `p` | 21 | ~2,052 |
| 7 | Reinterpret modulo `p^2` (free), lift `y' + p g -> y`, `|y| <= B_y` | `p^2` | Hermite, `4 B_y + 1` | 14 | ~140 |
| 8 | `W`-encode folded into SlotToCoeff | `p^2` | linear | 4 | ~48 |
| 9 | Unpack to the computation ring (ring switch) | | | 0 | 1 |

Notes on the table:

- **Why step 5 sits between the two digit steps.** The noise digit must go first: the `W`-slot map multiplies
  noise coefficients by Gaussian-period weights modulo `p^3` and makes them full range. The client's integers are
  `W`-slot values, so the truncation must come after the decode.
- **Noise bound `B`, derived from the normal-basis table** (`normal_basis_mul_table`): an output coordinate of a
  product draws on at most `sum_a |c[a][b][k]| <= 14` terms per nonzero coordinate of the other factor (the
  `gamma_W = 239` bound sums over both factors). With rounding errors `|d_i| <= 1/2` and a sparse key of Hamming
  weight `h~ = 32`, `|d_0 + d_1 s~| <= 1/2 + 7 h~ = 224.5`, a worst-case bound. A dense ternary key gives
  `(1 + 14 N) / 2 = 2^21.0` at `N = 294,912`, above `(p - 1) / 2 = 2^19.0`. The heuristic 10-sigma value with
  `sum_a c[a][b][k]^2 <= 58` is 124 (sparse) and 9,748 (dense).
- **Polynomial degrees, derived by Hermite interpolation.** On `w = J + p z` modulo `p^3` the noise polynomial
  needs `f(J) = J (mod p^3)`, `f'(J) = 0 (mod p^2)` and `f''(J) / 2 = 0 (mod p)` at the `2B + 1` nodes, so
  `deg f <= 3(2B + 1) - 1 = 1,352` for `B = 225`. The lift needs two conditions per node, so `4 B_y + 1 = 4,097`
  for `B_y = 1,024` (room for `M <= 14` at the worst-case GEMM). Both restrict the interpolation to a bounded
  digit, which is the idea 2024/115 develops with null polynomials. The full-range digit of step 6 cannot be
  bounded: Chen-Han's lowest-digit-retain polynomial has degree `(e - 1)(p - 1) + 1 = p` for `e = 2` (2022/1363
  Lemma 4).
- **Key switches.** The polynomials use Paterson-Stockmeyer with baby step `k`: `p / k + k + log2 p` non-scalar
  multiplications and `deg` scalar multiply-adds (2022/1363 section 7.1). The counts above use `k = sqrt(deg)`.
  The linear maps use a three-stage decomposition in `X` plus one 18-term stage in `W` with baby-step giant-step
  (2022/1363 Table 1). The `W` stage uses the existing `sigma` rotations (`sigma_slots`).
- **Okada-Player-Pohmann does not help here.** Their norm trick evaluates a degree-`D` polynomial in about
  `2 log2 D` key switches, but only when the slot degree `d` exceeds `D` (their Corollaries 4.3 and 4.5). Our
  `D = p` is far above any slot degree.

### Ring and modulus chain

Depth per step, as in the table: 56 levels, plus one for the trace. Bits per level, derived:

- **Heuristic accounting.** A ciphertext product costs `log2 t + 15` bits per level and a linear or scalar level
  `log2 t + 10`. This is the canonical-embedding growth `sqrt(N)`-ish at a 6-sigma tail, plus `log2 sqrt(58)` for
  the normal-basis product variance.
- **Worst-case accounting, as C127's `noise_bound` does it.** `log2 t + 43` and `log2 t + 22`: an `l_inf`
  product bound of `N * 14` per multiplication at `N = 294,912`.

| | heuristic | worst-case |
|---|---:|---:|
| CoeffToSlot (`t = p^3`) | 280 | 328 |
| noise digit (`t = p^3`) | 894 | 1,214 |
| `W`-decode | 50 | 62 |
| full-range digit `G` | 1,149 | 1,721 |
| lift (`B_y = 1,024`) | 764 | 1,140 |
| SlotToCoeff | 200 | 248 |
| post-refresh computation (three 54-bit primes, as today's `Q P`) | 162 | 162 |
| **`log2 Q`** | **3,499** | **4,875** (4,709 with `B_y = 256`) |

Special primes for hybrid key switching add 54 bits (one prime, `alpha = 1` as in C127) to about 250 (`dnum = 6`
at 54-bit digits).

Security, primal uSVP core-SVP from our estimator (dense ternary, `CBD(1)`). The script's dual search did not
finish in two minutes at these dimensions; at the deployed size the two coincide (`beta = 574`,
`notes/c127-ctct-private-lora.md` line 56).

| `N` | `log2 Q P` | classical | quantum |
|---|---:|---:|---:|
| 9,216 (deployed) | 162 | 167.6 | 152.1 |
| 9,216 | 216 | 112.4 | |
| 147,456 (`n = 8192`) | 3,170 | 128.2 | 116.3 |
| 147,456 | 3,560 (heuristic chain) | 108.6 | 98.6 |
| 294,912 (`n = 16,384`) | 3,750 (heuristic chain) | 263.7 | 239.3 |
| 294,912 | 5,130 (worst-case chain) | 172.6 | 156.6 |
| 294,912 | 6,300 | 129.4 | |

What this gives:

- **The current `Q P = 2^162` at `N = 9,216` holds none of it.** The refresh alone is 3,300 to 4,700 bits, and
  the 128-bit ceiling at `N = 9,216` lies between 162 and 216 bits.
- **At `n = 8192` (`N = 147,456`, all slots degree 1 for `p = 1,032,193`) the heuristic chain lands near 109
  bits.** Trimming every step brings it to about 123 bits (derived; 3,260 bits gives 123.2): `B_y = 256`
  (-110 bits), heuristic `B = 124` (-75), two-stage linear maps (-110), `alpha = 1` special prime. The
  worst-case chain does not fit at this `N`.
- **Recommended: `n = 16,384`, `N = 294,912`, message in the index-2 subring `Z[Y^2, W]`.** `p = 1,032,193 =
  1 + 16,384 * odd`, so Frobenius acts as `Y -> Y^16,385 = -Y`, the slots have degree 2, and the Frobenius-fixed
  subring is exactly `Z[Y^2, W]` (`n = 8192`). This is thin bootstrapping (2022/1363 Figure 4): 147,456 values per
  ciphertext, one digit removal per ciphertext, one extra key switch for the slotwise trace
  `w + sigma_p(w)` (kills the odd powers and their noise; the factor 2 is invertible modulo `p`). Both
  accountings fit at 128 bits: about 264 bits heuristic, about 173 bits worst-case. The doubled ring is the price
  of keeping C127's certified worst-case bounds.
- **Primes.** Data primes `= 1 mod 127 * 2^15` at 54 bits (the existing Montgomery code takes `p < 2^55`), so the
  `W` slot transform of `PrimeRing` applies unchanged: 65 limbs (heuristic) to 90 (worst-case).
- **Sparse key.** `h~ = 32` at the bottom modulus only, as in 2024/1587 section 6 and 2025/1104 section 5.1.

## 3. Cost of one refresh

### Operation counts (recommended set, per refresh ciphertext of 147,456 values)

- Key switches: about 2,384 with `k = sqrt(p) = 1,016`, or 2,880 with `k = 512` (`p / k + k` for `G`).
- NTTs: one key switch at the middle of step 6 (`L = 31` data limbs, `dnum = 6`, `alpha = K = 6`) is
  `L + dnum (L + K - alpha) + 2K + 2L = 285` limb transforms of 294,912 points (derived, counted as in the measured
  relinearization below). That is about 680,000 limb transforms per refresh.
- Plaintext multiplies: about `p = 1.03 * 10^6` ciphertext-scalar multiply-adds in step 6, plus about 6,000 in the
  other polynomials and a few hundred diagonal multiplies in the linear maps. At the baby-step level (32 limbs, two
  components) step 6 is `1.03 * 10^6 * 2 * 32 * 294,912 = 1.95 * 10^13` 54-bit multiply-adds (derived). In
  Paterson-Stockmeyer form this is one GEMM: a `(p / k) x k` coefficient matrix times the `k x (words)` matrix of
  baby powers. It runs on the same byte-sliced int8 path as the tensor GEMM.

### Scaling the measured kernels

From `notes/gpu-fhe-rx6750xt.md`:

- `fwd_r2` transforms 4.72 M points per prime in 1.12 ms (line 218). That is 237 ps per point and limb for 18
  butterfly stages plus the 18-point slot transform. At `n = 16,384`, with 14 stages, it is about 200 ps
  (derived: `14/18` of the butterfly share plus the slot share).
- The measured relinearization does 18 limb transforms where the count above gives 12 (lines 236-238), so counted
  transforms get a factor 1.5.
- The key inner product streams at 340 GB/s (line 460). The int8 GEMM path runs `2.8 * 10^11` 54-bit
  multiply-adds per second (line 168: `1.08 * 10^10` in 38.8 ms).
- Datacenter parts: per key switch, the larger of the HBM bytes of a fused schedule (`L + 2 dnum (L + K) +
  4 (L + K) + 2L` limb-components, 1.58 GB at `L = 31`) and a four-step NTT on the int8 matrix units (two
  radix-128 passes, 49 int8 products per 54-bit product). This is the method of the costed-hardware table of
  the GPU note (lines 420-450), with rates from `notes/accelerator-specs-fhe-cost.md`. The scalar GEMM uses the
  54-bit multiply-add rates of that table (B200 `4.6 * 10^13`, MI300X `2.7 * 10^13`, TPU v6e `1.9 * 10^13`).

| per refresh ciphertext, derived | key switch | `G` baby step `k` (memory) | total, heuristic chain | total, worst-case chain |
|---|---:|---|---:|---:|
| RX 6750 XT | 41 ms | 64 (12 GB card: 9.6 GB of baby powers) | ~12 min | ~17 min |
| B200 | 0.49 ms (compute-bound) | 512 (77 GB) | 1.8 s | 2.6 s |
| MI300X | 0.84 ms | 512 | 3.1 s | 4.4 s |
| TPU v6e | 1.19 ms | ~180 (32 GB) | ~8.5 s | ~12 s |

What constrains each part:

- **RX 6750 XT: memory capacity.** With `k = 64` step 6 needs about 16,000 key switches, and the scalar GEMM
  alone is 70 s.
- **Key memory.** The roughly 30 CoeffToSlot keys at the top level are about 2 GB each at full size (derived:
  `2 dnum (L + K) N * 8` bytes with `L + K ~ 76`). B200 and MI300X hold them as seeded halves; TPU v6e and the
  RX 6750 XT must stream them. Streaming time is not in the table.
- **All parts.** Step 6 is 85 to 95% of the time.

### Against the client refresh

Per token, KBN as proposed (`notes/fhe-native-archs.md` line 70, `validation/results/fhe_arch_cost_model.json`):

- **Volume.** 71 refreshes carry `80,745,984` bytes. At 40.5 bytes per element per instance and two instances
  (line 58), that is 996,864 refreshed values per token, or 6.76 refresh ciphertexts of 147,456 values with the
  slots full (derived).
- **Client refresh.** 10.0 s per token at 100 Mbit/s and 50 ms RTT, as computed there. With a single plaintext
  modulus `p^2` (one instance) it is 40.4 MB + 71 RTTs = 6.8 s (derived).
- **Server refresh, throughput.** B200: 12 to 17 s per token. MI300X: 21 to 30 s. TPU v6e: about 57 s. RX 6750
  XT: about 85 min.
- **Latency.** A full batch (512 sequences on the `X` axis) has 71 refresh points per token in series. At about
  14,000 values per refresh point per sequence, each point is about 49 refresh ciphertexts: tens of seconds on
  B200. Per token in series that is several minutes for the batch. The client path is 71 round trips of 50 ms
  plus transfer.
- **Break-even on the link.** At 10 Mbit/s the single-modulus client refresh is 36 s per token, above the B200
  figure. At 100 Mbit/s it is below.

Scope of this result. It is a cost model, not a measurement. It holds at one placement (KBN as proposed: 71
refresh points and about 997,000 refreshed values per token), one parameter set (`p = 1,032,193`, `N = 294,912`,
the polynomial degrees of section 2), one link (100 Mbit/s, 50 ms RTT) and the devices costed. Under those
assumptions the exact server-side refresh is slower than the client refresh in both throughput and latency: by
1.2 to 2.5 times on B200 and by orders of magnitude on the RX 6750 XT. What would move it:

- **Link speed.** The client refresh is linear in bytes and round trips. Below about 25 to 40 Mbit/s (where the
  single-modulus client refresh reaches 12 to 17 s per token: `323 Mbit / rate + 3.55 s`), or at a much longer
  RTT, the B200 refresh is cheaper in throughput.
- **Values per refresh ciphertext.** The key-switch and scalar counts are per ciphertext, and a ciphertext holds
  147,456 values. A schedule that refreshes fewer values per token (narrower refresh points, fewer of them)
  scales the server cost down linearly. The single plaintext modulus also halves the client bytes; that is already in
  the 6.8 s figure.
- **Smaller digit polynomials.** The full-range digit costs `~2 sqrt(p)` key switches and `~p` scalar products,
  and `p` is pinned near `2^20` by the int8 GEMM growth. Better polynomials (2024/115 reports
  `O(sqrt(p) e^(1/4))`-type gains, and Chen-Han's degree `p` is half of the Hermite `2p - 1` the toy uses)
  change the constant. A GBFV-style plaintext with lower noise growth per level (2024/1587 Table 1) would
  shorten the chain and might bring `N = 147,456` back. Either would move the B200 figure toward or below the
  client figure.
- **Accelerator class.** The scalar step is an int8-matrix GEMM and the key switches are bandwidth- and
  int8-bound. A part with several times B200's int8 or HBM rate moves the comparison proportionally. On parts
  without an int8 matrix unit (RX 6750 XT) the scalar step alone exceeds the client refresh.

## 4. Placement

The cost is per value refreshed, so refresh the narrowest tensor, and only the ciphertexts whose bound says the
next operation would not fit:

- **Where.** After the down-projection on the `d`-wide residual, never on the FFN hidden width (`4d`). On the
  rank-`r` LoRA intermediate after `relinearize_extract_rank` (`r` `R`-ciphertexts), never on the `R2` tensor
  (4.7 M points per prime, `notes/c127-ctct-private-lora.md` line 115).
- **When.** The per-operand bound machinery that `lora_forward_operand` and `causal_conv` already use
  (`notes/fhe-native-archs.md` lines 33-39) is the trigger: refresh when the next operation's worst-case bound
  would exceed `p^2 / 2`.
- **Mixers.** A public LTI filter that the client applies during a refresh today becomes a `causal_conv` run in
  the post-refresh levels.

Ciphertexts per refresh point. In the computation ring (`n = 512`, 18 channels x 512 tokens = 9,216 values per
`R`-ciphertext, `encode_x`), the count is per 512-token batch. A refresh ciphertext packs 16 of them
(`X = Y^32`, shifts `Y^(2i)`).

| tensor | `n = 512` ciphertexts | refresh ciphertexts | refresh ciphertexts per token, slots full |
|---|---:|---:|---:|
| residual, `d = 4608` | 256 | 16 | 1/32 |
| residual, `d = 2048` | 114 | 8 (7.1 full) | 1/72 |
| LoRA intermediate, `r = 32` | 2 | 1 (1/8 full) | 1/4608 |
| KBN as proposed, all 71 refreshes | | | 6.76 |

Packing is one key switch (the 16 shifted ciphertexts are summed under `s(Y^32)` first, then switched to the
refresh key). Unpacking is one key switch to `s(Y^32)` plus traces over `Gal(R_b / R)`. Those automorphisms fix
`s(Y^32)`, so the trace needs no key switches.

## 5. Security assumptions

- **RLWE** over `Z[Y, W] / (Y^16,384 + 1, O_W)`, `N = 294,912`, uniform ternary secret, `CBD(1)` noise, at
  `log2 Q P` of about 3,750 (heuristic chain) or 5,130 (worst-case chain): 264 or 173 bits classical core-SVP,
  primal model. The dual attack was not evaluated at this size. This is the same algebraic assumption C127 uses
  now (small-secret Ring-DLWE on the Gaussian-period ring; 2026/927 Theorem 9) at a larger dimension.
- **Circular security (KDM).** The bootstrapping key is an encryption of the sparse key under the main key,
  `Enc_s(s~)`, and the switch to `s~` uses `Enc_{s~}(s)`. Relinearization uses `Enc_s(s^2)` and the linear maps use
  `Enc_s(sigma(s))`. Bootstrapping is secure only under circular security of these encryptions (2022/1363
  section 3). C127 already assumes it for its `sigma` and orbit keys.
- **Ring-switching keys.** Packing and unpacking add `Enc_{s_b}(s(Y^32))` and `Enc_{s(Y^32)}(s_b)`, a two-key
  cycle. The small-ring secret `s` must only ever appear at moduli where `N = 9,216` is secure, so unpacking happens
  after mod-switching to at most `2^162`.
- **Sparse-secret encapsulation** (eprint 2022/024, as used in 2024/1587 section 6 and 2025/1104 section 5.1),
  Hamming weight `h~ = 32`, at the bottom modulus (two data primes plus a special prime, about 162 bits). The
  papers' main key is itself sparse (`h = 256`); here the main key stays dense ternary. Our estimator models a
  secret only by its standard deviation and has no sparse-secret hybrid or combinatorial attack, so it cannot
  certify `h~ = 32`. That needs the lattice-estimator with sparse attacks before any use.
- **Hamming weight and correctness.** The sparse key is also what makes the noise digit certifiable in the worst
  case (`B = 225`, section 2). A dense key needs the heuristic bound (`B ~ 9,750` at 10 sigma) or a second noise
  digit.
- **Probabilistic correctness.** With the heuristic chain, a refresh fails with small probability. If failures or
  decryptions are observable this is the IND-CPA-D setting, with known attacks on exact schemes (eprint 2026/2546).
  The worst-case chain (the `N = 294,912` set) avoids that at the cost in section 3.

## 6. Smallest correct implementation

Goal: a refresh that is bit-identical to decrypt, `round(x M / p)`, re-encrypt, at toy parameters on the CPU,
in a new module next to `c127_ctct_lora.rs`.

**Status: built** as `crates/dark-pouw/src/c127_bootstrap.rs`, in five stages. Its arithmetic is self-contained:
from the deployed module it reuses only `normal_basis_mul_table` and `DEG_W` (and `slot_matrices` in one test).
The deployed key form, BGV drop and RNS digits are re-implemented over a runtime prime chain, because
`c127_ctct_lora.rs` fixes `L = 2` at compile time.

1. Slots modulo `p^e` (`SlotTr`, Teichmüller-lifted roots) and the C127 values encoding.
2. `digit_retain_poly`: Hermite interpolation of multiplicity `e`, which covers the full-range digit
   (degree `2p - 1`, not Chen-Han's `p`), the noise digit and the lift.
3. A leveled toy BGV over primes `= 1 mod 127 * 2n * p^3`: BGV drop, alpha = 1 hybrid key switching and
   relinearized products.
4. The Galois group, hoisted linear maps by generalized diagonals, and the CoeffToSlot, `W`-decode and
   values-to-plaintext matrices.
5. ModRaise (BGV form), log-depth polynomial evaluation, `refresh` and `client_refresh`.

The toy uses the actual weight of its dense ternary key for the noise bound
(`(1 + 14 |s|_1) / 2 + 1`), and a single linear-map level per map (all 72 Galois elements) instead of the
baby-step giant-step decomposition. Build-queue run at `54cf53d` (job `6960936720bae9`): all 30 `c127_bootstrap` tests pass in 16 s. These
include:

- the end-to-end refresh, bit-exact against `round(v M / p)` and against `client_refresh` for `M = 1` and 7;
- three refresh rounds alternating with a plaintext product;
- the three mutation tests, each of which gives a wrong plaintext as required.

Measured parameters: the key's noise-digit bound is `B = 351` (noise polynomial of degree 2,107, against the
worst-case 504 / 3,029 planned below for an all-nonzero key). The refresh leaves 5 of 44 levels.

The plan below was written before the build; the table of components still describes what each part reuses.

**Toy parameters.**

- Ring: `n = 4`, `N = 72`. The Galois group `(Z/8)^* x C_18` has order 72 and acts simply transitively on the
  slots.
- Plaintext prime: `p = 3,049 = 1 + 3 * (127 * 8)`, so `p = 1 mod 127` and `= 1 mod 8`. All slots have degree 1,
  and the existing `zeta`-based slot matrices apply after a Hensel lift.
- Plaintext moduli: `t = p^2 = 2^23.1`, with `p^3 = 2^34.7` during the noise digit.
- Polynomials: the dense-key worst-case noise bound `(1 + 14 * 72) / 2 = 504 < p / 2` needs no sparse key.
  Degrees: noise 3,029, `G` 3,049, lift (`B_y = 64`) 257.
- Chain: about 40 levels at about 41 bits, about 30 primes `= 1 mod 127 * 8`.
- Security is irrelevant at this size; tests only, like `n < 512` today.
- Linear maps: done naively as `sum_g c_g sigma_g(ct)` over all 72 group elements. Any `Z/p^e`-linear map on
  `R/p^e` has that form when the group acts simply transitively on degree-1 slots.

| Component | Reuses (in `c127_ctct_lora.rs`) | New lines, est. |
|---|---|---:|
| Leveled RNS chain of `L` primes; BGV mod-switch dropping the last prime | `PrimeRing::new`, `FastNtt`, `slot_apply`; the `ModDown` correction `delta = T [u T^{-1}]_P` of `mod_down(u, shape, tmul)` with `tmul = p^e` (fits `u64`) | 150 |
| Prime-power plaintext encoding modulo `p^e`: Hensel-lifted `zeta`, extended-Euclid inverses, `u128` arithmetic (`TMod` asserts `t < 2^31`; `slot_matrices` inverts by Fermat) | `slot_matrices`, `TMod::encode/decode` | 60 |
| `R`-sized `ct x ct` product and relinearization with a key for `s^2` (C127 has only `R2` tensor products) | `KsKey::gen` (`KeyShape::R`, target `s^2`), `mod_up`, `ks_acc_rkey`, `mod_down_pair` | 100 |
| Galois automorphisms on `R`-ciphertexts, with keys | `C127Ring::galois_index`, `SecretKey::galois(h)`, `sigma_slots`, `GaloisKeys::gen` pattern, hoisting as in `add_automorphisms` | 60 |
| Generic linear map by generalized diagonals; diagonals for CoeffToSlot, SlotToCoeff, `W`-decode/encode | `slot_matrices` (`W` part), `ntt_exponents` (`X` evaluation points) | 150 |
| ModRaise in BFV form (2022/1363 eq. 9) and the bootstrapping key at plaintext `p^3` | the coefficient-domain switch pattern of `switch_q0_to_out`; `encrypt` with a coefficient-form message; a coefficient-form `mul_plain_rvec` | 70 |
| Digit polynomials: Hermite interpolation modulo `p^e` (noise digit, lift) and lowest-digit retain `G` | none | 100 |
| Log-depth polynomial evaluation (Paterson-Stockmeyer) with scalars modulo `p^e` | the `ct x ct` product above | 80 |
| Divide by `p` (multiply by `p^{-1} mod q`, `t <- t / p`); reinterpret (`t <- t p`) | none | 20 |
| Refresh driver with worst-case bound checks per step (refuse `|x M| >= p^2 / 2`, refuse `|y| > B_y`) | the `NoiseBound` / `check_noise` style | 80 |
| Tests | `decrypt_rvec`, `crt_center_mod_t` generalized to `L` primes | 250 |
| **Total** | | **~1,100** |

The largest change is structural: `L = 2`, `RNS_PRIMES` and `OUT` are compile-time constants throughout
`c127_ctct_lora.rs`, and there is no modulus chain. Everything else exists in pieces.

Tests that would refute it:

- **Bit-exactness.** For random `x` in all 72 slot positions with `|x M| < p^2 / 2`: decrypting the refreshed
  ciphertext equals `round(x M / p)` computed by the client path (decrypt, round, re-encrypt), and the refreshed
  ciphertext survives a `ct x pt` multiply followed by a second and a third refresh.
- **Negative tests.** Each of these must give a wrong plaintext: one coefficient of `G` off by one; the noise-digit step
  skipped; the `W`-decode step skipped (truncating normal-basis coefficients instead of slot values); one
  diagonal of CoeffToSlot off by one; the lift skipped (output read modulo `p^2` without cleaning the top digit).
- **Refusals.** The driver refuses `|x M| >= p^2 / 2` and an output bound above `B_y`.

## Not settled here

- **Measurements.** Nothing in sections 2 and 3 is measured. The per-key-switch figures scale the RX 6750 XT
  relinearization by limb-transform count, and the datacenter figures are rooflines.
- **Bits per level.** The +15 and +43 bits per level are derivations, not noise measurements. The worst-case
  chain is what C127's `noise_bound` style would certify.
- **GBFV's lever.** GBFV's low-norm plaintext modulus cuts bits per level (2024/1587 Table 1: 11 to 18 bits per
  level at `p = 2^16 + 1`). It would shrink the chain and might bring `n = 8192` back. It needs a
  characteristic of the form the GBFV families allow, plus bootstrapping theory over the Gaussian-period subring
  that 2026/927 leaves open. `1,032,193 - 1 = 63 * 2^14` is not of the form `b^k`.
- **A different split of the work.** Removing the noise digit and keeping the CRT pair for computation, with
  truncation left to the client, would remove no round trips (section 1). Only reducing the per-token magnitude
  growth (fewer bits per GEMM) changes the refresh count.
