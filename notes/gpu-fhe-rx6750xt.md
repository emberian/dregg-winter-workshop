# The C127 `ct x ct` datapath on an RX 6750 XT

`crates/dark-pouw/src/c127_gpu.rs` runs the homomorphic datapath of the C127 `ct x ct` scheme
(`src/c127_ctct_lora.rs`, [`c127-ctct-private-lora.md`](c127-ctct-private-lora.md)) as Vulkan compute kernels:
the RNS NTT, the `W`-slot transform, `ModUp`, the key inner product, `ModDown`, both relinearization modes
(`HybridR2` and the `GaloisBsgs` orbit untwist), both stage tensors, the trace over `W` and the output switch,
composed into the whole server side of the encrypted rank-`r` LoRA `X A B`. At `n = 512`, `K = 5120`, `r = 32`
that pass takes 84.5 ms (`HybridR2`) or 112.3 ms (`GaloisBsgs`) as one submission with operands and keys on the
device, and its output ciphertext is bit-identical to the CPU's. The earlier RX 6750 XT result in this repository
([`vulkan-dark-pouw-rx6750xt.md`](vulkan-dark-pouw-rx6750xt.md)) is the Dark-PoUW miner, which is an int8 GEMM and
no FHE primitive.

Every kernel computes canonical residues, so each phase is compared word for word with its CPU function. Raw
results: `validation/results/gpu_fhe_rx6750xt.json`.

## What runs on the device

Kernels are GLSL compute shaders in `crates/dark-pouw/shaders/fhe/`, compiled to SPIR-V that is checked in next
to the source (`tools/regenerate_spirv.sh --check` recompiles and compares; the compiler version is pinned in
`shaders/fhe/GLSLANG_VERSION`). They are loaded through the existing `dlopen` Vulkan FFI (`src/vulkan_ffi.rs`),
which now holds several pipelines per device. Residues are 54-bit primes in 64-bit words; RDNA2 has no 64-bit
multiplier, so a 128-bit product is four `umulExtended` (32 x 32 -> 64) partial products.

| Kernel | Computes | CPU function it must equal |
|---|---|---|
| `ntt.comp` | Negacyclic NTT / INTT, Harvey lazy butterflies with Shoup twiddles, same network and lazy ranges as the CPU. One workgroup (256 invocations) holds `S` adjacent length-`n` lines in workgroup memory for all `log2 n` stages; rows or plane columns. | `FastNtt`, `ntt_rows`, `ntt_cols` |
| `slot.comp` | The 18 x 18 Hankel `W`-slot transform per point as the 82-multiplication CRT cyclic convolution over `x^18 - 1`. | `SlotConv::apply` |
| `pointwise.comp` | `ModUp` digit extension, `ModDown` delta and division, add, copy. | inside `mod_up`, `mod_down` |
| `xof_a.comp` | Keccak-p[1600, 12] sponge with 64-bit rejection sampling: row `r` of a key's `a` half from the public seed. | `KsKey::a_rows` |
| `ks_ip.comp` | Both components of the two-digit key inner product, one 128-bit accumulator and one Montgomery reduction per component. | `ks_acc_r2key` |
| `gemm_i8.comp` | The same GEMM through packed unsigned 8-bit dot products (`v_dot4_u32_u8`): operands split into 7 bytes, 13 diagonal `u32` accumulators per output, 49 dot products per output per 4 contraction steps. The default where the device has `shaderIntegerDotProduct`. | `tensor`, `tensor_rank` |
| `bsgs.comp` | The index moves of the `GaloisBsgs` untwist: gather of each orbit's `R` element, the giant-step automorphism, the split of orbits without a giant step, the scatter back to `R2` (through the inverse map point -> orbit, so no atomics). | `untwist_s_z` |
| `slot_conv.comp`, `ntt_from.comp`, `ntt_md.comp` | Fused `ModUp` / `ModDown`: inverse slot transform, centred conversion and forward slot transforms in one kernel; an NTT pass that reads another buffer; an NTT pass that ends in `u = (u - delta) / P`. Off by default (see below). | `mod_up`, `mod_down` |
| `gather.comp`, `gemm.comp` | The per-(prime, slot) modular GEMM of the stage tensors. A workgroup owns a 64 x 64 output tile, each invocation a 4 x 4 block of it; 32 contraction steps of the tile's operand rows are staged in workgroup memory as 27-bit limb pairs, and each product is three 32 x 32 -> 64 multiplications summed lazily in 64 bits. | `tensor`, `tensor_rank` (`mod_gemm_abt`) |
| `extract.comp` | The first `r` `Z`-coefficient columns of an accumulator. | `extract_cols` |
| `ks_ip_r.comp` | The key inner product with `R`-sized keys under a slot rotation, and the rotated copy of `c_0`; an indexed mode gives each `R` element its own key (the orbit keys). | `ks_acc_rkey`, `sigma_slots` |
| `out_switch.comp` | CRT of the `P` and `q_1` residues for the one-pass `ModDown` by `P q_1`; the switch `q_0 -> q_out` to canonical residues. | `mod_down_to_q0`, `switch_q0_to_out` |

Composed on the host in `c127_gpu.rs`: `fwd` / `inv` on `R2` and `RVec` layouts, `mod_up`, `mod_down`,
`ks_acc_r2key`, `relin_accumulate`, `relinearize`, `tensor`, `tensor_rank`, `relinearize_extract_rank`,
`trace_w_rvec`, `relin_switch_out` and `lora_forward`. Every stage writes the layout the next one reads, so the
forward pass runs without returning to the host. `GpuFhe::batched` records a whole computation into one
Vulkan submission: each dispatch is followed by a compute barrier and a GPU timestamp, so per-kernel times inside a
batch are timestamp intervals rather than submit-to-fence wall times.

### The three memory levers of Terrazzo (eprint 2026/1870)

- **Keys from a seed.** Only the `b` half of a key-switching key is uploaded. The `a` half is expanded on the
  device from the 32-byte seed, in one of two modes: *streamed* (re-expanded into a transient tile in every inner
  product, nothing kept) or *resident* (expanded once per key set and kept). Either way it never crosses the bus.
- **Tiling.** The NTT is tiled at the finest grain there is: a line never leaves workgroup memory between its
  first read and its last write. The key inner product takes a tile size in rows.
- **Decoded axes.** The secret key has no `Z`, so an `R2` ciphertext is `n` independent RLWE ciphertexts over `R`,
  one per `Z`-coefficient. `tensor_rank` uses that: the right operand's `b` enters with `Z` in coefficient form and
  only `r` of its `n` columns are computed.

What the measurements say about them is in "How the construction maps onto the hardware" below. Streaming the
keys and tiling the inner product do not pay on this card; expanding keys on the device, keeping NTT lines in
workgroup memory and the decoded `Z` axis do.

## Bit-exact gate

`c127_gpu_fhe_bench` runs `c127_gpu::gate` before it times anything and exits non-zero on any differing word.
At `n = 512` (`N = 9,216`, 4,718,592 words per `R2` RNS component), `K = 5120` (`K_1 = 285`), `r = 32`, the gate
makes 136 comparisons over 557,294,080 words on real ciphertexts with real `HybridR2` keys (101 comparisons over
377,653,248 words with `GaloisBsgs` keys), plus checks that each fused and int8 comparison actually ran the kernel
it names (the separate-pass and native kernels would give the same words):

- row and column NTT and INTT, the slot transform both ways, `fwd_r2` / `inv_r2`, the `RVec` layout, for all three
  primes and for 1, 2 and 8 lines per workgroup;
- seed expansion of every `(digit, prime)` of a key, and a tile starting mid-key;
- `mod_up`; the key inner product with whole-component tiles, 7-row tiles and resident `a`; `mod_down`;
  `relin_accumulate`; `relinearize`;
- `mod_up` and `mod_down` in both implementations (separate passes and fused), on `R2` and on the `RVec` layout;
- with `GaloisBsgs` keys: the orbit untwist, `relin_accumulate` and `relinearize`;
- `tensor` and `tensor_rank` with both GEMM kernels (native words and int8 dot products);
- one batched computation of about 12,000 dispatches (the 7-row-tile inner product), which makes the batch
  resubmit itself twice when its timestamp pool fills (4,095 dispatches per submission, 11,853 in all);
- `relinearize_extract_rank`, `trace_w_rvec` and `relin_switch_out`, each fed by the previous device stage;
- the output of `lora_forward`, one submission per kernel and as one batch, against the CPU's downloadable output
  ciphertext (both components modulo `q_out`).

All are equal. The 110 comparisons of the first `HybridR2` port were equal on both drivers that expose the card (AMDVLK 2025.Q2.1 and Mesa 24.2.8 RADV), which compile
the SPIR-V with different shader compilers, and at the profile shape `K_1 = 8`, `r = 8` as well. The CPU path's own
correctness (decryption to the exact integer product) is the existing test `ct_x_ct_lora_is_exact_in_both_relin_modes`;
the gate shows the device computes the same ciphertext.

Teeth: each mutation below must make the gate report a mismatch, and does. A gate that compared nothing, or
compared the device with itself, would pass all of them.

| Mutation | Words differing |
|---|---:|
| One bit of one forward twiddle in the device table (prime 0, index 2) | 2,359,296 |
| One coefficient of the `s_Z` key's `b` half off by one on the device | 1 |
| One coefficient of `c_3` off by one before relinearization | 18,874,368 |
| One coefficient of an operand ciphertext off by one before the tensor | 1,024 |
| The same, with the int8 dot-product GEMM | 1,024 |
| One coefficient of the `sigma^9` trace key off by one; compared at the output of the batched forward pass | 9,437,184 |
| One inverse slot leaf of `P` off by one; compared after the fused `ModDown` | 55,296 |
| One coefficient of one baby-step orbit key off by one (`GaloisBsgs`) | 16 |

## Measurements

Device: AMD Radeon RX 6750 XT (RDNA2, 12 GB GDDR6, 432 GB/s, 2,560 shader lanes at up to 2.6 GHz = 13.3 TFLOPS
single precision), AMDVLK 2025.Q2.1. Host: Intel Core i9-12900, 22 worker threads. `n = 512`. Every figure is the
minimum of 5 runs. Device time is the wall time of the driver call with every submission waited on; the CPU
column is the same function on the same inputs on the same host.

The host is shared. In the first-port subsections below, the per-phase table was taken with it nearly idle and the
forward-pass table was taken while other jobs kept its load average between 14 and 29 (24 hardware threads): the device column moves little under that load
(a relinearization is 32.0 ms idle and 36.2 ms loaded), the CPU column moves a lot (648 ms idle, 1,040 ms
loaded), so the CPU / device ratios in the forward-pass table overstate the gap and are not the claim. The
recorded EPYC figures are.

### Current state: one submission, int8 GEMM, both relinearization modes

Taken with the host nearly idle (load average 1 to 9, the upper end from this benchmark's own CPU side), AMDVLK,
the binary at `210c5f2`. Device times are wall times of the driver call; the kernel breakdowns inside a batch are
GPU timestamp intervals. CPU times are the same functions on the i9-12900 (22 threads) and on the 32-core EPYC
(per-phase run of the same benchmark; see below).

| Forward pass stage (`K = 5120`, `r = 32`) | i9 CPU ms | EPYC CPU ms | Device ms, `HybridR2` | Device ms, `GaloisBsgs` |
|---|---:|---:|---:|---:|
| Stage-1 tensor (`tensor_rank`, int8 GEMM) | 371 | 359 | 24.5 | 23.8 |
| `relinearize_extract_rank` | 577 | 1,049 | 28.9 | 44.8 |
| `trace_w_rvec` | 72 | 213 | 7.4 | 7.3 |
| Stage-2 tensor | 209 | 206 | 5.1 | 5.1 |
| `relin_switch_out` | 675 | 1,128 | 32.6 | 48.3 |
| **Whole pass, one submission per kernel** | 2,021 | 3,085 | 97.6 | 128.9 |
| **Whole pass, one submission** | | | **84.5** | **112.3** |
| Whole pass, one submission, native-word GEMM | | | 87.0 | 119.1 |
| Whole pass, one submission, fused `ModUp` / `ModDown` | | | 85.9 | 113.1 |

The CPU columns are `HybridR2`; the EPYC per-phase run used `HybridR2` only. With `GaloisBsgs` the i9 takes
2,884 ms for the whole pass (986 and 1,086 ms for the two relinearizing stages). `GaloisBsgs` uploads 258 MB of
evaluation keys against 455 MB for `HybridR2`; its orbit index moves (`bsgs.comp`) take 17 ms of the pass, and are
the part with the worst memory access (the scatter reads one word per orbit, `18 n` words apart).

What each change bought, `HybridR2`, operands and keys on the device:

| Change | Before | After |
|---|---:|---:|
| One submission instead of one per kernel (365 dispatches) | 107.5 ms | 90.5 ms |
| int8 dot-product GEMM instead of the native-word kernel | 87.0 ms | 84.5 ms |
| Fused `ModUp` / `ModDown` | 84.5 ms | 85.9 ms (not taken) |

**One submission.** Recording the pass into one command buffer removes 365 submit-and-wait round trips: 17 ms
of 107.5. A relinearization goes from 32.3 to 28.3 ms.

**Fusion did not pay.** `slot_conv.comp` replaces, per digit, an inverse slot pass, two conversion passes and two
forward slot passes by one kernel; `ntt_from.comp` folds `ModUp`'s copy into the first inverse NTT pass and
`ntt_md.comp` folds `ModDown`'s subtraction and division into the last forward NTT pass. Across two runs each the
relinearization took 28.1 and 28.3 ms with separate passes and 28.9 and 29.1 ms fused; the forward pass 90.8 and
87.0 ms against 87.9 and 90.4 ms. The passes removed (copy, conversion, the `md_fin` step: about 3 ms) were cheap,
and one invocation doing three slot transforms (5.9 ms) is slower than the passes it replaces doing one each
(5.3 ms): the fused kernel holds 36 residues per invocation and runs at lower occupancy. The fused path stays in
the code, gated, behind `--fuse`; the default is the separate passes.

**The int8 GEMM, measured.** The GEMM kernel of the full tensor at `K_1 = 285` (`1.08e10` 54-bit
multiply-accumulates), 10 runs interleaved with the native kernel, GPU timestamps:

| Kernel | min ms | median ms | max ms |
|---|---:|---:|---:|
| Native 64-bit words (`gemm.comp`, 4 x 4 outputs per invocation) | 48.2 | 58.0 | 60.3 |
| int8 dot products (`gemm_i8.comp`, 2 x 1 outputs per invocation) | 38.8 | 39.3 | 39.4 |

Two later runs of the same comparison gave minima of 47.0 / 39.3 ms and 51.9 / 39.1 ms. At `K_1 = 32` the kernels
take 5.15 and 4.54 ms. The int8 kernel runs `1.08e10 x 49 = 5.3e11` byte products in 38.8 ms, `1.4e13` int8 MAC/s,
about half the card's packed-dot peak (2,560 lanes x 2.6 GHz x 4 = `2.7e13`). The native kernel's time drifts by
20% between interleaved runs where the int8 kernel's does not. The register blocking was swept, every variant
through the gate: 2 x 1 outputs per invocation with 32 contraction steps per chunk is fastest (39.2 ms); 2 x 2
gives 42.5, 4 x 2 47.4, 1 x 2 58.8, 2 x 4 69.1, and 4 x 4 spills registers and takes 601 ms.

This corrects the estimate the first version of this note made ("a third of the native-word kernel"): that took
the miner's 3.0e12 int8 MAC/s as the packed-dot ceiling, but the miner's rate includes its hashing. On this card
the byte-decomposed form of the 54-bit GEMM is faster than the native-word form, by 1.2 times (minima) to 1.5
times (medians).

### The first port, one submission per kernel

#### The whole forward pass

`lora_forward` at `K = 5120` (`K_1 = 285`), `r = 32`, operands and all evaluation keys on the device, `a` halves
resident.

| Stage | CPU ms, loaded host | Device ms | EPYC-Milan 32 vCPU ms, recorded |
|---|---:|---:|---:|
| Stage-1 tensor (`tensor_rank`, `K_1 = 285`, `r = 32`) | 651 | 30.5 | 661 - 694 |
| `relinearize_extract_rank` | 939 | 33.3 | 1,856 - 1,860 |
| `trace_w_rvec` (32 `R`-ciphertexts) | 149 | 11.8 | 361 - 384 |
| Stage-2 tensor (`tensor`, `K_1 = 32`) | 313 | 6.6 | 215 - 223 |
| `relin_switch_out` | 1,057 | 34.2 | 1,907 - 1,931 |
| **Whole server pass** | 3,339 | **115.2** | 5,035 - 5,055 |

The EPYC column is the two `HybridR2` runs of the end-to-end benchmark in
`validation/results/c127_ctct_lora.json` (same functions, same `K`, `r` and `n`; that run has 512 tokens and
5,120 output columns where this one fills the ring, which changes the messages and not the work). Against it the
device pass is 44 times faster. Across five invocations on the loaded host the CPU pass took 2.7 to 3.4 s; an idle
measurement of the whole pass on this host was not obtained.

Kernel time inside the pass (112.9 ms in 365 dispatches): GEMM 34.6 ms, row NTT 21.0, column NTT 14.2, key inner
products 11.9, slot transform 10.3, `ModUp` / `ModDown` pointwise 5.8, copies 4.2, gather 3.4, adds 2.2,
extraction 2.0, output switch 1.8, the trace's inner products and rotations 1.4.

A caller whose ciphertexts live on the host also pays 36 ms to upload `ct(X)`, `ct(A)`, `ct(B)` (178 MB) and 44 ms
to download the output (75 MB as one word per coefficient; the wire format is 38 bits), 196 ms in all. Loading the
evaluation keys is 171 ms once per key set (455 MB of `b` halves uploaded, the `a` halves expanded on the device).

RADV runs the pass in 296 ms: its stage-1 tensor takes 165 ms where AMDVLK takes 30.5.

#### Per phase, operands on the device

| Phase | CPU ms | Device ms | CPU / device |
|---|---:|---:|---:|
| NTT rows, one `R2` component (9,216 length-512 transforms) | 3.74 | 0.46 | 8.0 |
| NTT columns, one `R2` component | 6.69 | 0.43 | 15.5 |
| Slot transform, one `R2` component | 4.84 | 0.27 | 17.8 |
| `fwd_r2` (slot + rows + columns) | 16.87 | 1.12 | 15.0 |
| `inv_r2` | 14.32 | 1.17 | 12.3 |
| Key `a` half from the seed, one `(digit, prime)` | 3.87 | 1.98 | 1.9 |
| `mod_up` of one component pair (2 digits x 3 primes) | 146.3 | 7.94 | 18.4 |
| Key inner product, one `R2` key, `a` streamed | 40.8 | 15.1 | 2.7 |
| Key inner product, one `R2` key, `a` resident | 40.8 * | 2.67 | 15.3 * |
| `mod_down` of an accumulator pair | 126.2 | 8.83 | 14.3 |
| `relin_accumulate`, `a` streamed | 517.1 | 48.5 | 10.7 |
| `relinearize`, `a` streamed | 648.4 | 58.8 | 11.0 |
| `relinearize`, `a` resident | 648.4 * | 32.0 | 20.3 * |

\* The CPU path has no resident-`a` form: it always re-expands the key's `a` rows inside the inner product. These
rows put the device's resident variant beside the CPU's only variant; the like-for-like rows are the streamed ones.

The transform rows are means of 16 back-to-back runs: a lone 1 ms dispatch is timed while the card is still
raising its clocks and reads 0.9 to 2.0 ms. The CPU relinearization varied between 590 and 700 ms across
invocations on this host; 648 ms is the run the table comes from.

Kernel time inside one resident-`a` relinearization (32.0 ms, 84 dispatches): row NTT 8.1 ms and column NTT
8.0 ms (18 each), slot 4.1 ms (18), key inner product 5.9 ms (6), `ModUp` / `ModDown` pointwise steps 3.1 ms,
copy and add 2.5 ms. With streamed `a`, seed expansion adds 25.5 ms (12 expansions) and becomes the largest
single item.

RADV runs the same SPIR-V 25% slower on relinearization (40.0 ms resident, 60.3 ms streamed).

The full tensor at `K_1 = 285` (`1.08e10` multiply-accumulates) takes 60.4 ms on the device, 51.8 ms of it in the
GEMM kernel.

### Host to device and back

| Transfer | Bytes | ms | GB/s |
|---|---:|---:|---:|
| Upload a tensor ciphertext (4 components x 2 primes) | 302 MB | 36.6 | 8.3 |
| Download a relinearized ciphertext (2 x 2) | 151 MB | 57.7 | 2.6 |
| Upload the `b` halves of both `R2` keys, once per key set | 453 MB | 56.7 | 8.0 |
| ... plus expanding both `a` halves on the device (resident mode) | 0 | 33.3 | |
| Upload two operand ciphertexts, `K_1 = 285` | 168 MB | 18.7 | 9.0 |

These are idle-host figures. Under the load described above the same transfers ran at 4.6 to 5.4 GB/s up and
1.7 GB/s down.

A relinearization whose input and output both live on the host costs 36.6 + 32.0 + 57.7 = 126 ms against
the CPU's 648 ms, and three quarters of that is the bus. The download path is the slow one: the staging buffer is host-cached
memory and is cleared after every read. Chained on the device (`tensor -> relinearize -> ...`) only the final
result crosses back.

### The per-phase EPYC baseline

`c127_gpu_fhe_bench --cpu-only --n 512 --k1 285 --rank 32` on the EPYC-Milan (32 dedicated vCPU, all used), at
`b9fa0c6`, through the build queue; copied into `validation/results/gpu_fhe_rx6750xt.json`
(`cpu_baseline_epyc_milan_32_vcpu`). The box was not idle: load average 6.9 before the run and 12.7 after.

| Phase | EPYC ms | i9 ms (idle, final run) | Device ms |
|---|---:|---:|---:|
| NTT rows, one `R2` component | 3.64 | 3.28 | 0.45 |
| NTT columns, one `R2` component | 15.4 | 5.78 | 0.44 |
| Slot transform, one `R2` component | 4.17 | 4.88 | 0.28 |
| `fwd_r2` / `inv_r2` | 22.5 / 21.6 | 17.0 / 14.4 | 1.12 / 1.18 |
| Key `a` half from the seed, one `(digit, prime)` | 4.47 | 3.88 | 1.98 |
| `mod_up` of one component pair | 176 | 148 | 7.97 |
| Key inner product, one `R2` key, `a` streamed | 30.4 | 41.3 | 15.1 (2.65 resident) |
| `mod_down` of an accumulator pair | 164 | 127 | 8.98 |
| `relin_accumulate` | 954 | 505 | 48.5 |
| `relinearize`, `a` streamed | 1,141 | 682 | 59.1 (28.3 resident, one submission) |
| `tensor`, `K_1 = 285` | 633 | 792 | 44.0 (int8) / 57.6 (native) |
| `tensor_rank`, `K_1 = 285`, `r = 32` | 363 | 406 | 25.3 / 32.9 |
| Whole forward pass | 3,085 | 2,021 | 84.5 |

The EPYC is slower than the i9 on the column transforms and everything built from them: its strided column passes
take 2.7 times as long, and they dominate `ModUp` and `ModDown`. It is faster on the key inner product and on the
tensor GEMMs. Its 3,085 ms whole pass is below the 5,035 to 5,055 ms recorded in
`validation/results/c127_ctct_lora.json` on the same machine because the CPU path has been optimized since then.
Against this per-phase EPYC run the device pass is 36 times faster (`HybridR2`, one submission).

Until `ec953ac` the device `mod_down` row ran on an uninitialised accumulator (pooled device memory) while the CPU
row ran on a real one; it now gets a device copy of the CPU's accumulator, made before its clock starts. The
time did not move (8.90 ms before, 8.98 ms after), since the kernels have no data-dependent branches beyond
conditional subtractions, but the row was not a same-input comparison and is now.

## How the construction maps onto the hardware, and where it stalls

- **NTT: fits the card, stalls at the integer multiplier.** A length-512 line is 4 KiB, and 8 of them are exactly
  the 32 KiB of workgroup memory the driver allows. One row pass reads and writes 75 MB in 0.46 ms, 163 GB/s, 38% of
  the card's bandwidth; the rest of the time is 21 M butterflies at one 64-bit multiply-high and two multiply-lows
  each. Putting 8 adjacent columns in one workgroup (so a stride step reads one run of 8 words) took the column
  pass from 1.04 ms to 0.44 ms inside a relinearization.
- **Key inner product: bandwidth-bound.** With resident `a`, one prime reads six components and writes two,
  302 MB in 0.89 ms: 340 GB/s, 79% of the card's 432 GB/s. No arithmetic change can make this more than 1.27
  times faster. It needs fewer bytes: smaller words, or fusing the inner product into the pass that produces the
  digits.
- **Seed-streamed keys: cost time here, save only memory.** Expanding one `(digit, prime)` of `a` on the device
  takes 1.98 ms, a rate of 19 GB/s of key material, twice the bus but 18 times slower than reading it from device
  memory. Streaming puts 25.5 ms into a 58.8 ms relinearization. It buys 453 MB of device memory and nothing
  else, and this workload uses under 2 GB of 12. Resident expansion keeps the one real benefit (the `a` half never
  crosses the bus, and key upload is halved) without the per-operation cost. Terrazzo's lever is for the regime
  where keys do not fit; that is not this regime.
- **Cache tiling: no gain at this driver granularity.** Tiles of 2,048 rows put the inner product's eight
  buffers in 67 MB, inside the 96 MB Infinity Cache, and the inner-product kernel time does fall from 3.13 ms to
  2.74 ms per key. But the tiles are separate submissions, and total time does not move (15.1 ms to 14.8 ms);
  at 256-row tiles it is 5.4 times worse (81.7 ms) and at 32-row tiles 29 times worse. Tiling would have to
  happen inside one submission to be worth having.
- **Tensor GEMM: bound by workgroup-memory reads, not by multiplies.** With one output per invocation the
  kernel ran `1.08e10` multiply-accumulates in 122 ms. Cutting each 128-bit product from four 32-bit partial
  products to three 27-bit limb products changed nothing (126 ms). Giving each invocation a 2 x 2 block of
  outputs, so two operand reads feed four products, halved it (63 ms); a 4 x 4 block gives 52 ms, `2.1e11` 54-bit
  MACs per second.
- **The int8 question, measured.** The byte-decomposed GEMM (`gemm_i8.comp`) beats the native-word kernel: 38.8
  against 48.2 ms (minima), at about half the packed-dot peak. Its bound is the dot-product issue rate and the
  13 accumulators per output (more outputs per invocation spill). With 31-bit primes a product would be 4 x 4
  bytes, 16 dot products instead of 49, and the same kernel shape would be three times cheaper per product;
  that is arithmetic on the measured rate, not a measurement, and it would need a different scheme.
- **The bus.** 8 GB/s up, 2.6 GB/s down. A datapath that returns to the host between operations is a bus
  benchmark.

## Open

- **Not measured:** an idle-box per-phase EPYC run (the one above ran at load average 7 to 13).
- **Not built:** barriers only between dependent dispatches; on-device expansion of operand ciphertexts' `a`
  halves from their seed (they are uploaded); bit-packing the output on the device before download; a
  coalesced layout for the `GaloisBsgs` scatter.
- The batch's automatic resubmission is gated; the descriptor-pool reset (a `run` with more than 4,096 distinct
  buffer sets) is exercised by the `GaloisBsgs` benchmark, where it first failed, but no gate check targets it.
- Encryption, key generation and decryption stay on the CPU.

## Reproduce

```
cd crates/dark-pouw
tools/regenerate_spirv.sh --check
cargo build --release --bin c127_gpu_fhe_bench
./target/release/c127_gpu_fhe_bench --n 512 --k1 285 --rank 32 --json lora.json
./target/release/c127_gpu_fhe_bench --n 512 --k1 285 --rank 32 --relin galois --json lora_galois.json
./target/release/c127_gpu_fhe_bench --n 512 --json k8.json
```

`--native-gemm` and `--fuse` select the non-default GEMM and `ModUp` / `ModDown` paths. `DPW_VK_DEVICE=<index>`
selects a device; `VK_DRIVER_FILES=<icd json>` selects the driver. `--n 16` runs the whole
gate in about a second.
