# Two walls in the single-server C127 path: plaintext-weight matmuls, and plaintext magnitude

Lane `fhe-exact`. Wall 1 (plaintext-weight matrix products through rotations and key switches) is built in
the real datapath on CPU and device, proved in Lean, and measured against the path it replaces. Wall 2
(client refreshes forced by plaintext magnitude) is analysed in
[`fhe-exact-bootstrap.md`](fhe-exact-bootstrap.md); its implementation status is stated there and in section 4.
Section 3 is the relinearization profile.

## 1. Plaintext-weight matrix products as one integer GEMM over ciphertext coefficients

### Construction

Decryption `(b, a) -> b + a s (mod Q)` is `Z`-linear. For a public integer matrix `W` (`K x N_out`) and `K`
ciphertexts, `(sum_k W_kj b_k, sum_k W_kj a_k)` decrypts to `sum_k W_kj (m_k + t e_k)`. Per RNS prime and per
component that is the product of the `(points x K)` residue matrix with `W`: no rotation, no key switch, no
NTT. An integer times a Montgomery residue is a Montgomery residue, so it runs on the stored
evaluation-domain words. This is the reduction THEMIS (eprint 2026/2264, section 2.4) and Sylph (arXiv
2601.18511) run on BLAS.

It needs the contraction index to be the ciphertext index. The `ct x ct` operand layout (`encode_x`) puts 18
channels in the `W`-slots of one ciphertext, and mixing slots takes slot rotations. The new layout
(`C127CtCt::encode_channels`) gives every channel its own ciphertext and uses all `18 n = 9,216` positions
(`W`-slot `l`, coefficient `X^x`) for tokens `l n + x`. A product then mixes whole ciphertexts and the 9,216
positions ride along as a batch. This is THEMIS's multi-batch slot filling: the cost of one call does not
depend on how many of the 9,216 positions hold tokens.

Code (`crates/dark-pouw`):

- `src/c127_coeff_gemm.rs`: `encode_channels`, `decode_channels`, `encrypt_channels`, `matmul_plain`, and the
  residue GEMM `coeff_gemm_residues` (each 54-bit residue as two 27-bit limbs through
  `limb_gemm::gemm_at_w`, `i32 x i8 -> i64`). `matmul_plain` refuses a call whose worst-case decrypted integer,
  `max_j ||W_j||_1` times the input's coefficient bound, reaches `Q / 2`.
- `shaders/fhe/gemm_pt.comp`, `GpuFhe::matmul_plain`: weights offset to bytes `w + 128`, residues as 7 bytes,
  one `v_dot4_u32_u8` per 4 contraction steps per byte. That is 7 dot products per output per 4 steps; the
  `ct x ct` GEMM `gemm_i8.comp` needs 49. The `-128 sum_k c_k` correction comes from a column-sum pass. The 7
  u32 diagonals are folded into a residue every 65,536 steps. A u32 holds 66,051 byte-product steps.
- The path it replaces, built from operations the `ct x ct` pass already had: `encode_plain_right` puts `W`
  in the `encode_a` layout as a plaintext right operand, `tensor_plain_rank` computes the `c_0, c_1` columns of
  the stage tensor (no `a_v`, so no `c_2, c_3` and no relinearization), and `trace_w_rvec` sums the 18 slot
  partials with three hoisted key-switch passes. `n` tokens per call, at most `n` output columns per block.

### What is proved (`lean/Hfhss/C127CoeffGemm.lean`)

- `gemm_relation`: in any commutative ring, `b_k + a_k s = m_k + t e_k + Q u_k` for every input gives the same
  relation for the `W`-weighted sums.
- `gemm_decrypts`: take integer coordinates on the ring through any additive, `Z`-homogeneous coordinate map.
  The code's basis `omega_w X^x` of `Z[X, W] / (X^n + 1, O_W)` is one. Outputs computed modulo `Q` then
  decrypt (centered lift modulo `Q`, then modulo `t`, as `crt_center_mod_t` does) to `sum_k W_kj m_k` in every
  coordinate, provided `(sum_k |W_kj|) B < Q / 2` for a bound `B` on every input's `m_k + t e_k`. There is no
  ring expansion factor: an integer scalar acts on each coordinate alone.
- `slots_of_gemm`, `channel_layout_matmul`: any slot decoding that is an integer-linear functional modulo `t`
  (`TMod::decode`, one slot-matrix row per slot) gives `sum_k W_kj X[tok][k] mod t`. The hypothesis is that
  each input's slots decode to its channel, which is what `encode_channels` and `TMod::encode` produce.
- `residues_determine_mod_Q` (with `q0_q1_bezout` for the deployed primes) and `montgomery_words_commute`:
  the two per-prime GEMMs on Montgomery words fix the result modulo `Q`.
- The kernel's arithmetic: `offset_weights`, `offset_byte_diagonals`, `diagonal_fits_u32_until_fold` with
  `fold_bound_is_tight` (66,051 steps fit a u32, 66,052 do not), `fold_fits_one_reduction` and
  `montgomery_restore`.

Not covered by a theorem: the kernel's indexing and packing, and the Rust indexing. The gate compares them
word for word.

Which link of the chain this closes: `channel_layout_matmul` is the statement about `matmul_plain`'s output
as decrypted by `decrypt_rvec` and decoded by `decode_channels`. It is about the same object (an `RVecCt`
modulo `Q = q_0 q_1` under the secret `s_X`) and the same relation (`b + a s = m + t e + Q u`) as the existing
LoRA pass. It feeds the existing pass only through a layout change, which is not built (section 5).

### Tests

- CPU (`c127_coeff_gemm::tests`, through the build queue):
  - the residue GEMM against a `u128` reference, at residues `0, 1, p - 1` and weights `-128, 127`;
  - the encrypted product at full occupancy (`t_tok = 18 n`), under both plaintext primes and CRT-combined,
    equal to the integer product, with measured noise at or below the bound;
  - refusal of an output bound at `Q / 2`, and of a wrongly sized `W`;
  - the replaced path decrypting to the product in every slot.
- Device gate (`gate::coeff_gemm`):
  - `matmul_plain` against the CPU word for word, one submission per kernel and as one batch, at `K = 37`,
    `N_out = 70` (neither a multiple of a tile or of 4);
  - the fold path at `K = 131,172`, every word `p - 1`, `w = 127` and `-128`. A kernel without folds would
    saturate and fail this; the first version of this check used `K = 65,636`, which it would not have;
  - a counter showing `gemm_pt` ran;
  - the replaced path (`tensor_plain_rank` then the device trace) against the CPU;
  - the mutation it must detect: one weight off by one.

### Measured

RX 6750 XT, AMDVLK, `n = 512`, operands, weights and keys on the device. Each figure is one submission,
minimum of 3, with the GPU idle for 15 s before each run. The binary is at `2e39807`; results are in
`validation/results/fhe_exact_pt_matmul.json`.

Gate first: at `n = 16` and `n = 128` (both relinearization modes) and `n = 512` (tensor stages and the
coefficient GEMM), every comparison is equal and every mutation is detected. The weight mutation changes 1,152
words at `n = 16`. `gemm_pt` uses 112 VGPRs and no scratch.

| Shape (`K`, `N_out`) | Coefficient GEMM, ms per call (9,216 tokens) | Slot tensor + trace, ms per call (512 tokens) | Per token: coefficient / slot | Equal calls, 512 tokens: coefficient / slot |
|---|---:|---:|---:|---:|
| 576, 512 | 11.09 | 46.48 | 1.20 us / 90.8 us (76x) | 11.09 / 46.48 (4.2x) |
| 5,120, 512 | 91.68 | 65.15 | 9.95 us / 127 us (12.8x) | 91.68 / 65.15 (0.71x) |
| 5,120, 5,120 | 1,063 | 645 | 115 us / 1,260 us (11.0x) | 1,063 / 645 (0.61x) |

CPU (the build box's 24 threads), `K = 576`, `N_out = 512`: the coefficient GEMM takes 370 ms per call and the
slot path 1,664 ms.

The slot path's time per call does not depend on the number of tokens (it fills `n = 512`), and neither does
the coefficient GEMM's (it fills 9,216). So the comparison turns on occupancy, and the two-point sweep has a
sign flip:

- At full occupancy (9,216 tokens per channel ciphertext: 18 sequences of 512, or one prefill of 9,216) the
  coefficient GEMM is 11 to 76 times cheaper per token.
- With one 512-token sequence and nothing else in the ciphertexts, the coefficient GEMM still pays for 9,216
  positions. It wins at small `K` (4.2x at `K = 576`, where the trace dominates the slot path). It loses at
  `K = 5,120` (0.61-0.71x), where the slot path's GEMM is over 512 tokens only.
- The crossover at `K = N_out = 5,120` is 1,063 / 645 x 512 = 844 tokens per ciphertext.

Where the time goes. Slot path at 5,120 x 5,120: the trace's key switches (NTT rows, slot transforms,
conversions, `ks_ip_r`) are two thirds of the device time, and the GEMM with its gather (211 ms) one third. Coefficient GEMM: `gemm_pt` is 99%.

Roofline of `gemm_pt` at 5,120 x 5,120: `6.76e12` int8 MACs in 1,052 ms is `6.4e12` MAC/s. That is half of
`gemm_i8`'s measured `1.4e13` on the same card, and a quarter of the `v_dot4` issue-rate estimate (`2.7e13`,
not published by AMD). The DRAM floor is 7 ms. Its 4 x 2 outputs per invocation read 0.54 workgroup-memory
words per dot product; `gemm_i8`'s 2 x 1 reads 0.21. The register-blocking sweep (`--gemm-pt-spv`) is in
section 1a. The sweep did not find a faster blocking.

### 1a. Register-blocking sweep of `gemm_pt`

Six builds (outputs per invocation `BR x BC`), each through the `n = 16` gate first (all equal, all mutations
detected), then timed at `n = 512` in one job, GPU idle for 15 s before each run (`validation/results/fhe_exact_pt_matmul.json`,
`sweep`):

| `BR x BC` | VGPRs | scratch bytes | 5,120 x 5,120, ms | 576 x 512, ms |
|---|---:|---:|---:|---:|
| 4 x 2 (default) | 112 | 0 | 1,586 | 10.94 |
| 2 x 4 | 104 | 0 | 1,671 | 10.61 |
| 1 x 4 | 74 | 0 | 1,730 | 16.17 |
| 2 x 2 | 78 | 0 | 2,018 | 9.58 |
| 1 x 8 | 126 | 0 | 2,063 | 16.10 |
| 4 x 4 | 48 | 592 | did not finish | 129.0 |

The default build took 1,586 ms here and 1,063 ms in the first run, on the same binary and shape. The host
was under CPU load from other jobs in both runs, and the idle check covers the GPU only. So the absolute
figures of this sweep are not reliable to better than that 49%; the ranking inside the run is what it shows.

Read at that scope: the hypothesis that workgroup-memory reads bound the kernel is refuted. 2 x 4 and 1 x 8
halve those reads per dot product and are not faster. The remaining suspect is the input re-read: each
workgroup covers 32 outputs, so the 1.51 GB of residues are read `N_out / 32 = 160` times (240 GB, against a
96 MB Infinity Cache), and wider output tiles did not cut the time either. Not done: the hardware counters
that would separate the two; a schedule that keeps a weight tile resident and streams the residues once per
output tile of several hundred columns; a quiet-host rerun of the default build.

### Cost on other hardware (derived from `accelerator-specs-fhe-cost.md`)

One call at `K = N_out = 5120`: `2 x 2 x 9,216 x 5,120^2 = 9.66e11` 54-bit-by-8-bit MACs. Byte-sliced, that is
`6.76e12` int8 MACs (7 per MAC). It reads `1.51 GB` of residues and writes `1.51 GB`, plus 26 MB of weights.
The intensity is about 2,200 int8 MACs per byte, so every device below is compute-bound on this shape.

| Device | Unit | Rate used (dense int8) | Time, one call (9,216 tokens) | Per token | DRAM floor |
|---|---|---:|---:|---:|---:|
| RX 6750 XT | `v_dot4_u32_u8` | 1.4e13 MAC/s (the measured rate of `gemm_i8.comp`) | 0.48 s | 52 us | 7.0 ms |
| MI300X | int8 matrix cores | 2.6e15 OP/s | 5.2 ms | 0.56 us | 0.58 ms |
| MI355X | int8 matrix cores | 5.0e15 OP/s | 2.7 ms | 0.29 us | 0.38 ms |
| B200 | int8 tensor cores | 4.5e15 OP/s | 3.0 ms | 0.33 us | 0.38 ms |
| B300 / GB300 | FP8 tensor cores, nibble-sliced (28 FP8 products per MAC) | 5e15 OP/s | 10.8 ms | 1.2 us | 0.38 ms |
| TPU v6e | int8 MXU | 1.836e15 OP/s | 7.4 ms | 0.80 us | 1.86 ms |

OP counts are 2 per MAC, as the vendors count them. Per-token figures are per plaintext prime; exact CRT over
both plaintext primes doubles them. The B300 row (derived): E4M3 holds the integers up to 16 exactly but not every int8, so the
residue is split into 14 nibbles and the weight into two (a signed high nibble and a low one): `14 x 2 = 28`
FP8 products per 54-by-8-bit MAC, each at most 225, with FP32 partial sums exact for up to 74,565 steps.

The cleartext projection of the same shape is `9,216 x 5,120^2 = 2.4e11` int8 MACs. The encrypted one is 28
times that per plaintext prime: 2 components, times 2 RNS primes, times 7 bytes. That ratio is the same on
every device.

## 3. Why one relinearization takes 28 ms here, and what was changed

### What a "relinearization" is in this scheme

`relinearize` switches the `c_2 s_Z` and `c_3 s_X s_Z` parts of a tensor ciphertext over `R2`, which has
`18 n^2 = 4,718,592` points per component per prime (37.7 MB). Modulo a prime, `R2` is `n = 512` copies of `R`
(`notes/c127-ctct-private-lora.md`, orbit untwist). So one call is the key switch of 512 ring elements of
dimension 9,216, under two keys, in one pass. Per ring element that is 54.5 us for both keys (27.9 ms / 512).
It is not comparable to a key switch of one ciphertext at `N = 2^16`; the comparable unit is bytes moved.

Bytes, from the GPU-timestamp study of the previous lane (`f5_n512`, RX 6750 XT, AMDVLK, `HybridR2`, resident
keys, one submission; these logs were taken before this lane and are first recorded here):

| Part | Kernels (dispatches) | GPU ms | Bytes moved | Bytes at 432 GB/s |
|---|---|---:|---:|---:|
| NTT passes | rows (18), columns (10), digit columns (8) | 14.40 | 36 passes x 75.5 MB = 2.72 GB | 6.3 ms |
| Key inner product | `ks_ip` (6) | 5.52 | 6 dispatches x (6 components read, 2 written) = 1.81 GB | 4.2 ms |
| Slot transform | `slot` (18) | 3.49 | 18 x 75.5 MB = 1.36 GB | 3.1 ms |
| Conversions, copies, adds, `ModDown` epilogue | `convert` (12), `copy` (4), `add` (4), `md_fin` (4) | 4.51 | | |
| **Whole relinearization** | 84 | **27.92** | | |

The physical floor (inputs `c_2, c_3` read once, both keys read once, the output pair written once) is about
1.2 GB, 2.8 ms. The current schedule moves several times that, because every NTT, slot and conversion pass
reads and writes a whole component.

Amdahl rows, same clock, GPU timestamp sums: every NTT pass and the inner product not run gives 8.24 ms, a
bound of 3.4 times on any change to the transforms and the inner product together. The inner product alone
not run gives 22.43 ms (1.24 times).

What bounds an NTT pass: one row pass moves 75.5 MB in 0.46-0.49 ms, about 160 GB/s, 37% of the card's
bandwidth. The build with the twiddle multiplies removed (`f5_nttcheap`: wrong results, timing only) runs a
row pass in 0.38 ms, so the multiplies are about 22% of a pass. A pass is therefore held neither by DRAM nor
by its multiplier, but by its structure: one radix-2 stage per workgroup-memory round trip and barrier, nine
per length-512 line, with two workgroups (32 KB of workgroup memory each) per CU to overlap them.

### The change: radix-4 stage pairs

`ntt_fwd_stages.glsl` (used by `ntt`, `ntt_from`, `ntt_md` and `ks_ntt`) and the inverse loop of
`ntt_body.glsl` now apply two stages per round. Stage `(m, t)` and stage `(2m, t / 2)` close over four
elements, so one invocation loads them, runs the four butterflies in registers and stores them. A length-512
line takes five rounds (four pairs and one single stage) instead of nine. The butterflies, twiddles and order
are those of the radix-2 network, so every intermediate word is the same; the gate's transform checks are the
correctness check.

Measured (same job, `n = 512`, the radix-2 build of the previous commit loaded with `--ntt-spv` /
`--ks-ntt-spv`, interleaved, two tries each; GPU timestamp sums, minimum of 10 interleaved runs):

| | radix-2 | radix-4 pairs |
|---|---:|---:|
| relinearize, separate `ks_ip` | 27.94 / 27.95 ms | 26.30 / 26.31 ms |
| relinearize, `ks_ntt` | 26.92 / 26.91 ms | 25.47 / 25.47 ms |
| NTT kernel time inside one relinearization (rows + columns + digit columns) | 14.42 ms | 12.82 ms |
| `lora_forward` (`K_1 = 8`, `r = 8`), one submission | 60.82 / 60.95 ms | 57.77 / 57.85 ms |
| all NTT passes and `ks_ip` not run (control) | 8.23 / 8.22 ms | 8.22 / 8.23 ms |

The control row does not move, so the gain is in the transforms: 11% of NTT time and 5.9% of the
relinearization. A row pass is still 0.48 ms against the 0.175 ms byte ideal. Halving the barriers and
workgroup-memory round trips did not halve the pass, so they are not the whole of its stall either. The
counters that would split the rest (memory latency at two workgroups per CU, LDS bank conflicts in the strided
column layout) were not read.

What it cannot do: the slot transform, conversions and copies (8.0 ms) are untouched, and the transform
passes still move whole components. The next levers, in order of the bytes they remove: the slot transform
fused into the row pass (both act on a point's 18 planes or its line, and a row-and-slot tile of 18 lines of
512 is 72 KiB, over RDNA2's 64 KiB but inside MI355X's 160 KB and B200's 228 KB); the inner product fused into
the last digit pass (`ks_ntt`, built, 4% on this card); 32-bit RNS limbs (twice the primes and half the
bytes per word; on this card the multiplies are not the bound, so the gain would come from bytes and occupancy).

## 4. Wall 2: plaintext magnitude and server-side refresh

Analysis: [`fhe-exact-bootstrap.md`](fhe-exact-bootstrap.md). In short:

- A refresh both resets noise and truncates. Bootstrapping alone only does the first. Truncating an exact
  integer plaintext homomorphically needs digit removal with a prime-power plaintext modulus `t = p^e`
  (Chen-Han, eprint 2022/1363). C127's two-prime CRT cannot be truncated on the server: `round(m / 2^k) mod t_i`
  is not a function of `m mod t_i` alone.
- The variant that fits: one plaintext modulus `t = p^2`, `p = 1,032,193` (splits fully in the C127 ring for
  `n <= 8192`; one digit is `2^19.98`, about one int8 GEMM's growth at `K = 4608`). The server divides by `p`,
  and any other scale is `round(x M / p)` with a public integer `M`.
- It needs a modulus chain of about 3,500 bits (heuristic noise) to 4,900 bits (worst case, as C127 is
  certified today). Today's `Q P = 2^162` at `N = 9,216` holds neither. The note's parameter set is
  `N = 294,912`.
- Its cost per refresh ciphertext of 147,456 values is about 2,400 key switches, 86% of them in one degree-`p`
  digit polynomial. Derived from our kernels, that is minutes on the RX 6750 XT (memory-bound by its 12 GB)
  and 1.8-2.6 s on B200.
- Assumptions by name: circular security of the bootstrapping key (and a two-key cycle from the ring-switching
  keys), and sparse-secret encapsulation at Hamming weight 32. The sparse key is not certified by our estimator.

The cost comparison against the client refresh is a cost model at one placement and one parameter set. It is
not yet argued out with a second reviewer; see that note for its scope and what would change it.

## 5. Open

- The layout change between the channel layout (`matmul_plain`) and the slot-packed layout of the `ct x ct`
  pass (`encode_x`) is not built. Going from slots to channels is a trace per channel (key switches); going
  from channels to slots is a plaintext multiply and sum per slot. Today a model built on both would pay for
  that change at every boundary between them.
- `gemm_pt.comp`'s register blocking (4 x 2 outputs per invocation) is not swept, and its driver statistics
  are in the job above.
- The CPU coefficient GEMM uses two 27-bit limbs through a generic `i32 x i8` GEMM. A byte-sliced CPU kernel
  using VNNI would be the CPU analogue of the device kernel and is not built.
- Wall 2 implementation: see `fhe-exact-bootstrap.md` for the stages built and not built.
- Review: Devin's weekly quota was exhausted, and Grok produced no findings in six attempts (the tool loop
  hung, and a 900 s single-turn run with the code pasted in returned nothing). The study-design review of
  the bootstrap cost verdict, which the lane rules require from a second model family, has therefore not
  happened. An independent read of the diff by a fresh agent of the same model found no wrong result. Its
  findings (unchecked bounds in the refresh and on the device path, a NaN bypass, a fold schedule that
  assumed KC divides KFOLD, a CRT test that could not fail, overclaiming comments) are fixed in `0b5e8bd`.
- The device `matmul_plain` now certifies its bound, but `DevRVec` does not carry one, so a chain of device
  operations still relies on the caller to thread the bound through.
- The refresh mutation tests assert only that the output differs from the right one. None of them shows
  that the noise polynomial's worst-case bound is large enough; the empirical ModRaise test samples random
  inputs.
