# Dark `Ternary Bonsai 2.5 27B` with MTP speculative decoding, mined on an RX 6750 XT

## 1. Scope

Every `PTQ1_0` matmul of all 64 layers of `Ternary-Bonsai-2.5-27B` and of the LM head (`output.weight`, also used by
the MTP draft head) runs under `Dark-PoUW`: the activation rows are encrypted under a three-custodian Compact
Matrix-LWE key, a miner computes the product on ciphertext residues inside the fused K-loop transcript, and the
custodians decrypt it. The decode loop, attention and Gated-DeltaNet recurrences, norms and the MTP block `blk.64`
(`Q4_0`) are stock llama.cpp. The code is the `dark-pouw` branch of a llama.cpp fork (`tools/dark-pouw/`, a
`LLAMA_MUL_MAT_HOOK_LIB` hook); the transcript, noise, commitment and decryption follow this crate, and the C++ code is
checked against vectors this crate writes (`src/bin/dpw_cpp_vectors.rs`).

Machine: Intel Core i9-12900 (16 threads on the P-cores), 123 GB RAM, AMD Radeon RX 6750 XT (Mesa RADV, Vulkan 1.4.313,
`shaderIntegerDotProduct`). Model: `Ternary-Bonsai-2.5-27B-PTQ1_0-mtp.gguf`. Results:
`validation/results/bonsai27b_mtp_dark_gpu.json`.

All parties run in one process. The miner, the three custodians and the client are separate code paths with separate
inputs; nothing is sent over a network, and the wire bytes in section 5 are what the messages would carry.

## 2. What changed

### 2.1 Vulkan miner in the hook

`dpw_mine.comp` (this crate's shader, measured bit-exact in `notes/vulkan-dark-pouw-rx6750xt.md`) is driven from C++
(`dark-pouw-vulkan.cpp`): weights resident in device memory, per-plane operands through a staging buffer, timestamps
for the kernel time. The hook compares the GPU transcript with the CPU miner at the first plane of every job row count
(`C'`, each tile's best ticket, its coordinates, winner and sub-tile counts) and aborts on any difference.

### 2.2 Batch-aware row tiles (the 128-row padding tax)

Before: a matmul of `T` rows was mined as `M = ceil(T / 128) 128` rows, so a `T = 1` decode step cost what a `T = 128`
step costs, and the denoise paid `r K N` for `E_R B'` regardless of `T`.

Now `M = ceil(T / 16) 16` (`DPW_PAD=16`, default; `DPW_PAD=128` restores the old behaviour). The last row tile may be
short (`Dims::rows_in_tile`): its `E_L` block is the row-major prefix of the full block, only its rows are mined,
hashed and committed, and the A-strip leaf index counts that tile's strips. For `M % 128 == 0` every formula is the old
one (the crate's pinned tests are unchanged). The Vulkan kernel has row-tile variants `TM = 16, 32, 64, 128`; the
denoise for few rows is `C = C' - (sum_l P_l) F_R - (A' - A) W`, which costs `n_out (r + K) N` instead of `r K N`.

### 2.3 Plane count and LWE dimension

Integer group scales `L = 127` (`|W_int| <= 127`). The plane count follows from the decryption window, and `D_LWE`
from the plane count (`CMLWE_D_LWE_BY_PLANES`: `<= 5: 2048, 6: 2560, 7: 3072, 8: 3584, 9: 4096`). Every Bonsai weight
(`K = 5120, 6144, 17408`) needs 7 planes, `Q = 2^55.1`, so `D_LWE = 3072`: 157.0 bits classical and 141.6 bits quantum
core-SVP against one corrupt custodian (`spikes/compact_mlwe_lwe_estimate.py --planes`). The keys each run used are in
the result file (`keys_by_k`).

### 2.4 Three-party final combine

Before: the client subtracted the three custodian partials from the miner output, ran the CRT and rounded, so it saw the
phase `Delta Z + E W`.

Now (`DPW_COMBINE=3pc`, default) each custodian reduces its own partials `G_p W` by CRT to a share of the phase mod `Q`
(custodian 0 adds the miner's `Y` and the public offset), and the zero-dealer 3-custodian `Ext2` smudging-free threshold
rounding of this crate (`NetworkedExt2Custodian` / `networked_round_phase_shares_3pc`, replacing the legacy semi-honest
`JointRoundParams::round_entry`) turns the three shares into `F_p61` shares of `Z = X W_int`. Its exactness window is
`|e W| <= Delta / 4`, half the single-party rounding's, so the 3-party parameters double `Delta` (`Delta > 12 K L`); every
Bonsai `K` still fits in 7 planes. The client sums the three shares because the rest of the llama.cpp forward is cleartext
at the client.

### 2.5 Per-call CPU work around the GPU

With mining on the GPU at about 3 ms per plane, the CPU-side steps of a call set the pace. Changes, all exact (same
residues, roots, tickets and shares; covered by the checks in section 3):

- Commitment: the tree stores only non-padding nodes, and the weight strips' lower levels (0..3) are cached per weight
  (`merkle_suffix`); root and paths are those of the full build. One `T = 1` call: 36.5 -> 6.9 ms (Apple M2 Max).
- Header noise: four TurboSHAKE256 noise streams per AVX2 Keccak-p[1600,12] call, and the `GL_r` invertibility check's
  row update in 16-bit SIMD lanes. Prep per plane (i9-12900, `T = 1`): gate 8.4 -> 3.6 ms, down 24.5 -> 7.8 ms.
- One pass over `W` per custodian for the partials of all 7 planes, and one for the miner's denoise of all planes;
  one pass over `S_p` per custodian for the encryption of all planes; no 4-row padding of a `T = 1` row in the int8 GEMM;
  the decoded weight in one persistent buffer.
- The CPU prepares plane `t + 1` while plane `t` mines (asynchronous Vulkan submission, two buffer slots).

## 3. Correctness checks

| Check | Where | Result |
|---|---|---|
| C++ miner vs this crate: root, `E_R`, `C`, best ticket and coordinates, winners, sub-tiles, RunningSum, stacked cheater, proof, tampered proof | `llama-dark-pouw-test` on `dpw_cpp_vectors` at `M = 128, 48, 16` | all equal |
| Historical C++ joint rounding vs legacy `JointRoundParams::round_entry` (superseded in Rust by `NetworkedExt2Custodian`) | same, 192 entries | all equal |
| Cached-suffix Merkle build vs full build | same | same root and paths |
| Vulkan transcript vs CPU miner, real `blk.0` gate and down, `T = 1, 4, 16, 64, 128` | `llama-dark-pouw-bench` on the i9-12900 + RX 6750 XT | bit-exact |
| Short last row tile in the crate | `short_last_row_tile_transcript_product_cheater_and_proof` | passes; #falsifier: a sub-tile row past `M` is rejected |
| Joint-rounding window | `test-cmlwe` | exact at `|e| = Delta/4 - 1`; #falsifier: 1,999 of 4,096 entries wrong at `Delta/2 - 1` |
| 3-party round trip `K = 512, 5120, 17408` | `test-cmlwe` | `sum of shares = X W_int`; no single share equals `Z`; #falsifier: a corrupted custodian partial is rejected |

## 4. Throughput

Prompt `"Write a Python function that returns the n-th Fibonacci number using iteration."` (14 tokens), greedy,
`--temp 0`. MTP: `llama-speculative-simple --spec-type draft-mtp --spec-draft-n-max 3`. Dark runs: every `PTQ1_0`
matmul of the 64 layers and the head through the hook (3-party combine, `L = 127`, 7 planes, `D_LWE = 3072`), llama.cpp's
own ops on the CPU (`-ngl 0 -t 16`; the hook's custom op needs host-resident weights). Stock runs: the same build without
the hook.

| Run | Decode | tok/s | Acceptance |
|---|---:|---:|---:|
| Stock, Vulkan (`-ngl 99`), plain | 69.7 ms/token | 14.35 | |
| Stock, Vulkan, MTP | 67 tokens in 4.19 s | 15.98 | 79.7% |
| Stock, CPU (`-ngl 0 -t 16`), plain | 399.9 ms/token | 2.50 | |
| Stock, CPU, MTP | 35 tokens in 13.07 s | 2.68 | 77.4% |
| **Dark, 16-row tiles, plain (final binary)** | **32.8 s/token** | **0.031** | |
| **Dark, 16-row tiles, MTP (final binary)** | **26 tokens in 407.2 s (15.7 s/token)** | **0.064** | **68.0%** |
| Dark, 16-row tiles, plain (denoise on the CPU) | 42.7 s/token | 0.023 | |
| Dark, 16-row tiles, MTP (denoise on the CPU) | 26 tokens in 528.9 s (20.3 s/token) | 0.049 | 68.0% |
| Dark, 128-row padding, plain (denoise on the CPU) | 168.4 s/token | 0.0059 | |
| Dark, 128-row padding, MTP (denoise on the CPU) | 14 tokens in 1,000.6 s (71.5 s/token) | 0.014 | 60.0% |
| Dark, first binary of this session (16-row tiles, before the CPU-side work in 2.5), MTP | 26 tokens in 1,651 s (63.5 s/token) | 0.016 | 68.0% |
| Earlier result, Apple M2 Max CPU miner, 128-row padding, MTP (llama.cpp branch `DARK_POUW_ARCHITECTURE.md` 8.3) | 106 s/token | 0.0094 | 76% |

- Under the dark path MTP gives 2.09x (32.8 / 15.7 s per token, final binary; 2.10x with the CPU denoise); stock Vulkan
  gets 1.11x. A dark matmul's cost is mostly per call, so a `T = 4` verify call costs 1.28x a `T = 1` call (106.9 vs
  83.4 ms), and every accepted draft token is nearly free. Stock GPU decode has little fixed cost to amortize.
- The dark outputs are the stock greedy tokens: the plain run gives `` ```python\ndef fibonacci(n):\n    """ `` (12
  tokens), and the MTP run continues `` Return the n-th Fibonacci number using iteration.\n    \n    The``, which is the
  stock plain-decode branch (stock MTP takes `Args:` at that near-tie).
- Final binary against stock Vulkan on the same box: 470x slower plain (32.8 s vs 69.7 ms per token), 250x with MTP
  (15.7 s vs 62.6 ms per token). Against the earlier Apple M2 Max CPU miner (106 s/token with MTP, 128-row padding):
  6.8x faster.
- The plain-decode wall time includes llama.cpp's own CPU ops for 64 layers (`-ngl 0`); stock CPU decode of the whole
  model takes 0.4 s/token, about 1% of the dark token.

## 5. The 128-row padding tax

Same binary (before the GPU denoise term), same prompt; `DPW_PAD=128 DPW_DENOISE=rank` reproduces full row tiles and
the rank-`2r` denoise.

| | 128-row padding | 16-row tiles | Ratio |
|---|---:|---:|---:|
| Plain decode | 168.4 s/token | 42.7 s/token | 3.9x |
| MTP decode | 71.5 s/token (14 tokens, 60% acceptance) | 20.3 s/token (26 tokens, 68%) | 3.5x |

Mean milliseconds per dark matmul call (all 64 layers and the head pooled):

| Step | `T = 1`, 128 rows | `T = 1`, 16 rows | `T = 4`, 128 rows | `T = 4`, 16 rows |
|---|---:|---:|---:|---:|
| Encryption (3 custodians) | 14.1 | 13.1 | 22.4 | 21.5 |
| Commitment | 7.0 | 4.5 | 6.8 | 4.3 |
| Prep (header noise, `A'`, `P`) | 39.0 | 24.1 | 39.6 | 25.6 |
| Mining (GPU wait) | 62.7 | 12.0 | 61.7 | 11.4 |
| Denoise | 285.8 | 36.1 | 281.7 | 40.6 |
| Custodian partials | 9.7 | 9.1 | 20.8 | 19.3 |
| Total | 430.3 | 108.5 | 444.8 | 134.1 |

At 128 rows the call cost does not depend on `T` (430 vs 445 ms), which is the padding tax; at 16 rows a `T = 4` verify
call costs 1.24x a `T = 1` call. The denoise at small `T` stays large because the noise `E_L E_R` has rank `M`, so
removing it costs `(A' - A) W`, a `T x K x N` product as large as the useful one; the final binary runs that term on the
GPU (section 6).

## 6. Final binary: the whole denoise correction on the GPU

The same kernel, run without hashing on `A' - A` in place of `A'` (with `P` and `F_R` as usual), computes
`sum_l ((A' - A)_l W_l + P_l F_R) = (A' - A) W + (sum_l P_l) F_R`, which is the whole denoise correction; the CPU only
subtracts it from `C'`. The first GPU denoise at each row count is compared with the CPU denoise (abort on a
difference). `blk.0` gate / down, per plane: CPU 10.9 / 12.0 ms, GPU 1.5 / 1.9 ms, equal.

| Run (final binary, 16-row tiles) | Decode | tok/s | Acceptance |
|---|---:|---:|---:|
| Dark, plain | 32.8 s/token (`T = 1` calls: 83.4 ms) | 0.031 | |
| Dark, MTP | 26 tokens in 407.2 s (15.7 s/token) | 0.064 | 68.0% |

Mean milliseconds per call in the final MTP run (`T = 4` verify calls: 3,208 of 4,435):

| Step | `T = 4` | Party |
|---|---:|---|
| int8 quantization, weight decode | 4.4 | client / miner |
| Encryption | 21.8 | custodians (3, sequential here) |
| Commitment | 4.3 | miner |
| Prep: header noise, `A'`, `P` (overlapped with the GPU) | 25.9 | miner, CPU |
| Mining (time waiting for the GPU) | 11.0 | miner, GPU |
| Denoise (GPU product + subtraction) | 12.8 | miner |
| Custodian partials `G_p W` (7 planes each) | 19.6 | custodians |
| CRT shares + joint rounding | 4.8 | custodians |
| Settlement (every 64th call) | 2.3 | verifier |
| Total | 106.9 | |

The head (`output.weight`, 5120 x 248,320; 35 calls, about 1.2 s each) is the most expensive single matmul. GPU kernel
time over the run: 156 s of 407 s.

## 7. Bytes on the wire

The parties run in one process; these are the bytes their messages would carry, from the hook's counters for the final
MTP run (26 decoded tokens, including the 14-token prompt pass):

| Message | Total | Per decoded token |
|---|---:|---:|
| Ciphertext residues to the miner (7 planes x `T x K` bytes) | 997 MB | 38 MB |
| Denoised residues from the miner (7 planes x `T x N` bytes) | 1,442 MB | 55 MB |
| Custodians' `F_p61` shares of `Z` to the client (3 x `T x N` x 8 bytes) | 4,942 MB | 190 MB |

The shares dominate because of the 248,320-wide head; they are sent as full 8-byte field elements.

## 8. Security parameters of the runs

`keys_by_k` in the result file, identical for every run: `K = 5120, 6144, 17408` all at 7 planes (`log2 Q = 55.12`),
`D_LWE = 3072` (the table value for 7 planes), 157.0 bits classical and 141.6 bits quantum core-SVP against one
corrupt custodian; `Delta = 2^23, 2^24, 2^25` (3-party combine). One key per `K`; no run reached the `2^16`-row sample cap
(`rekeys = 0`). Fidelity checks in every run: the GPU transcript equals the CPU miner at the first plane of each row
count; every 64th call is settled by Freivalds modulo `p61` and `M61` (70 of 70 accepted in the final MTP run); on
every 8th call 64 columns are compared with the `f32` `PTQ1_0` product (mean relative error 0.80%, max 3.1%, from the
int8 activations and 7-bit group scales).

## 9. Open

- The client still reconstructs `Z` from the three shares, because the rest of the llama.cpp forward (norms,
  attention, Gated-DeltaNet recurrences, sampling) is cleartext at the client. Carrying the shares into an MPC
  evaluation of those layers is what the 3-process layer of `bonsai27b_full_layer0_3proc` does for one layer.
- The 3-party combine is simulated in one process: the dealer streams are derived from a per-call seed known to the
  process. Separate custodian processes with pairwise seeds (as in `bonsai27b_full_layer0_3proc/mpc.rs`) are not wired
  into the hook.
- The stacked-H cheater has no Vulkan variant (`GPU_NOWEIGHT` is refused); its CPU ratio is in the bench JSON.
- Custodian work (encryption, partials, rounding) runs on the miner box's CPU in sequence; it is 43% of a `T = 4`
  call. With separate machines it would run in parallel per custodian.
- Prep (header noise and the `GL_r` checks) is CPU work overlapped with GPU mining; on `K = 17408` it is still longer
  than the GPU's plane time.
- Qwen3.5-0.8B through the 3-custodian MPC path (KL / perplexity against `fp16`) is not done.
