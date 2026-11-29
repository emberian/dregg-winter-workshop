# The C127 `ct x ct` datapath on an RX 6750 XT

`crates/dark-pouw/src/c127_gpu.rs` runs the homomorphic datapath of the C127 `ct x ct` scheme
(`src/c127_ctct_lora.rs`, [`c127-ctct-private-lora.md`](c127-ctct-private-lora.md)) as Vulkan compute kernels:
the RNS NTT, the `W`-slot transform, `ModUp`, the key inner product, `ModDown`, the `HybridR2` relinearization,
both stage tensors, the trace over `W` and the output switch, composed into the whole server side of the
encrypted rank-`r` LoRA `X A B`. At `n = 512`, `K = 5120`, `r = 32` that pass takes 115 ms with operands and keys
on the device, and its output ciphertext is bit-identical to the CPU's. The earlier RX 6750 XT result in this repository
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
| `gather.comp`, `gemm.comp` | The per-(prime, slot) modular GEMM of the stage tensors. A workgroup owns a 64 x 64 output tile, each invocation a 4 x 4 block of it; 32 contraction steps of the tile's operand rows are staged in workgroup memory as 27-bit limb pairs, and each product is three 32 x 32 -> 64 multiplications summed lazily in 64 bits. | `tensor`, `tensor_rank` (`mod_gemm_abt`) |
| `extract.comp` | The first `r` `Z`-coefficient columns of an accumulator. | `extract_cols` |
| `ks_ip_r.comp` | The key inner product with `R`-sized keys under a slot rotation, and the rotated copy of `c_0`. | `ks_acc_rkey`, `sigma_slots` |
| `out_switch.comp` | CRT of the `P` and `q_1` residues for the one-pass `ModDown` by `P q_1`; the switch `q_0 -> q_out` to canonical residues. | `mod_down_to_q0`, `switch_q0_to_out` |

Composed on the host in `c127_gpu.rs`: `fwd` / `inv` on `R2` and `RVec` layouts, `mod_up`, `mod_down`,
`ks_acc_r2key`, `relin_accumulate`, `relinearize`, `tensor`, `tensor_rank`, `relinearize_extract_rank`,
`trace_w_rvec`, `relin_switch_out` and `lora_forward`. Every stage writes the layout the next one reads, so the
forward pass runs without returning to the host. The relinearization mode is `HybridR2`; `GaloisBsgs` is not
ported.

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
makes 110 comparisons over 433,099,264 words on real ciphertexts with real `HybridR2` keys:

- row and column NTT and INTT, the slot transform both ways, `fwd_r2` / `inv_r2`, the `RVec` layout, for all three
  primes and for 1, 2 and 8 lines per workgroup;
- seed expansion of every `(digit, prime)` of a key, and a tile starting mid-key;
- `mod_up`; the key inner product with whole-component tiles, 7-row tiles and resident `a`; `mod_down`;
  `relin_accumulate`; `relinearize`;
- `tensor` and `tensor_rank`;
- `relinearize_extract_rank`, `trace_w_rvec` and `relin_switch_out`, each fed by the previous device stage;
- the output of `lora_forward` against the CPU's downloadable output ciphertext (both components modulo `q_out`).

All 110 are equal on both drivers that expose the card (AMDVLK 2025.Q2.1 and Mesa 24.2.8 RADV), which compile
the SPIR-V with different shader compilers, and at the profile shape `K_1 = 8`, `r = 8` as well. The CPU path's own
correctness (decryption to the exact integer product) is the existing test `ct_x_ct_lora_is_exact_in_both_relin_modes`;
the gate shows the device computes the same ciphertext.

Teeth: each mutation below must make the gate report a mismatch, and does. A gate that compared nothing, or
compared the device with itself, would pass all five.

| Mutation | Words differing |
|---|---:|
| One bit of one forward twiddle in the device table (prime 0, index 2) | 2,359,296 |
| One coefficient of the `s_Z` key's `b` half off by one on the device | 1 |
| One coefficient of `c_3` off by one before relinearization | 18,874,368 |
| One coefficient of an operand ciphertext off by one before the tensor | 1,024 |
| One coefficient of the `sigma^9` trace key off by one; compared at the output of the forward pass | 9,437,184 |

## Measurements

Device: AMD Radeon RX 6750 XT (RDNA2, 12 GB GDDR6, 432 GB/s, 2,560 shader lanes at up to 2.6 GHz = 13.3 TFLOPS
single precision), AMDVLK 2025.Q2.1. Host: Intel Core i9-12900, 22 worker threads. `n = 512`. Every figure is the
minimum of 5 runs. Device time is the wall time of the driver call with every submission waited on; the CPU
column is the same function on the same inputs on the same host.

The host is shared. The per-phase table below was taken with it nearly idle. The forward-pass table was taken
while other jobs kept its load average between 14 and 29 (24 hardware threads): the device column moves little under that load
(a relinearization is 32.0 ms idle and 36.2 ms loaded), the CPU column moves a lot (648 ms idle, 1,040 ms
loaded), so the CPU / device ratios in the forward-pass table overstate the gap and are not the claim. The
recorded EPYC figures are.

### The whole forward pass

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

### Per phase, operands on the device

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
| Key inner product, one `R2` key, `a` resident | 40.8 | 2.67 | 15.3 |
| `mod_down` of an accumulator pair | 126.2 | 8.83 | 14.3 |
| `relin_accumulate`, `a` streamed | 517.1 | 48.5 | 10.7 |
| `relinearize`, `a` streamed | 648.4 | 58.8 | 11.0 |
| `relinearize`, `a` resident | 648.4 | 32.0 | 20.3 |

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

The forward-pass table uses the EPYC stage times already in the repository. A per-phase run of this benchmark's
CPU side on that machine (`c127_gpu_fhe_bench --cpu-only`) has been requested and is not in hand; see "Open".

## Against published GPU FHE

No published lattice-FHE per-operation result on an AMD consumer GPU, or through Vulkan, was found; the closest
non-CUDA results are OpenCL on a data-centre Instinct MI100 (GME, MICRO 2023) and SYCL on undisclosed Intel GPUs.
The comparisons below are therefore across vendors, word sizes and ring shapes, and every rate is derived here
from a figure quoted from the paper's table. One radix-2 negacyclic NTT of length `N` is `(N / 2) log2 N`
butterflies.

**NTT throughput.** One `R2` component row pass is `9,216 x 256 x 9 = 21.2 M` butterflies in 0.46 ms.

| Source | GPU (GB/s, SP TFLOPS) | Word | Butterflies / s | per GB/s | per TFLOPS |
|---|---|---|---:|---:|---:|
| This work, rows / columns | RX 6750 XT (432, 13.3) | 54-bit in 64 | 4.6e10 / 4.9e10 | 1.1e8 | 3.5e9 |
| Özcan et al., eprint 2022/1222, Table IV: 128 NTTs, `N = 2^14`, 303.19 µs | RTX 3060 Ti (448, 16.2) | 64-bit | 4.8e10 | 1.1e8 | 3.0e9 |
| same, 176.1 µs | RTX 3060 Ti | 32-bit | 8.3e10 | 1.9e8 | 5.1e9 |
| WarpDrive, HPCA 2025, Table VII: 468 KOPS at `N = 2^16` | A100 80 GB (1935, 19.5) | 32-bit | 2.5e11 | 1.3e8 | 1.3e10 |
| Phantom, eprint 2023/049, Table 4: one NTT, `N = 2^16`, 22.82 µs | A100 80 GB | 64-bit | 2.3e10 | 1.2e7 | 1.2e9 |

On 64-bit words the card matches the RTX 3060 Ti, the published device nearest to it in bandwidth and arithmetic.
The Phantom row is one unbatched transform and is bounded by launch latency, which its authors say; the WarpDrive
row assumes its "operation" is one single-limb NTT. Our transforms are 9,216 short lines that each fit in
workgroup memory, a favourable shape that a single `N = 2^16` transform does not have.

**Key switching.** Measured in coefficient-limbs of ciphertext switched per second (ring degree x `Q` limbs, per
polynomial switched; `N l` for Phantom, `N` x 19 for Terrazzo). One relinearization here switches two `R2` polynomials of 2 limbs each: 18.9 M
coefficient-limbs in 32.0 ms (resident `a`), with 2 digits and 3 `QP` limbs.

| Source | GPU | Parameters | Time | Coeff-limbs / s | per GB/s | per TFLOPS |
|---|---|---|---:|---:|---:|---:|
| This work, `relinearize` | RX 6750 XT | 54-bit, 2 digits, 3 `QP` limbs | 32.0 ms | 5.9e8 | 1.4e6 | 4.4e7 |
| Phantom, Table 5, hybrid key switch | A100 80 GB | 64-bit, `N = 2^16`, `l = 44`, `k = 15`, dnum 3 | 1,870 µs | 1.5e9 | 8.0e5 | 7.9e7 |
| Terrazzo, Table 14, HMult + relin + rescale per `Y` slice | RTX 5090 (1792, 104.8) | 31-bit, `N = 2^16` per slice, 19 limbs, dnum 3 | 0.117 ms | 1.1e10 | 5.9e6 | 1.0e8 |

Per unit of memory bandwidth we are 1.7 times ahead of Phantom on the A100 and 4.3 times behind Terrazzo on the
RTX 5090. Per unit of arithmetic we are behind both, by 1.8 and 2.3 times. The Terrazzo row moves 31-bit words:
counted in bits rather than limbs, its lead per GB/s is 2.5 times.

**Where we lose, and why.**

- *Word size.* A 54-bit residue costs a four-part 128-bit product and a 128-bit Montgomery reduction on a GPU
  whose multiplier is 32 bits wide. The 31-bit primes of Terrazzo, Cheddar and WarpDrive cost one widening
  multiply and one single-word reduction per product. This is the largest term and it is a parameter choice of
  the scheme (three 54-bit primes), not of the port.
- *One submission per kernel.* Every dispatch is its own queue submission with a fence wait. A relinearization is
  84 of them, and with small inner-product tiles the submissions cost more than the kernels (see below).
- *Unfused passes.* `ModUp` is copy, INTT, convert, slot, NTT, NTT as six passes over the buffer per digit and
  prime; the CUDA libraries fuse base conversion into the NTT's first or last stage.
- *The slot transform.* It has no counterpart in a power-of-two CKKS ring: 13% of a relinearization.
- *Readback at 2.6 GB/s.*

Caveats that cut the other way: the published key-switch numbers are for `N = 2^16` with tens of limbs, where
key material is gigabytes and resident on the device; ours is `N = 9,216` with three limbs but an `R2` component
is 512 times `N`, and the whole working set of a relinearization (under 2 GB with resident keys) fits in 12 GB. None of the
published figures include host transfer either.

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
- **The int8 question.** The miner on this same card sustains 3.0e12 int8 MACs per second through the packed
  4 x 8-bit dot product. A 54-bit product decomposed into 7 x 7 bytes is 49 int8 MACs, so a byte-decomposed GEMM
  has a ceiling of about 6e10 54-bit MACs per second before limb recombination: a third of the native-word
  kernel on RDNA2. The byte-decomposed form is what an int8 systolic array
  ([`tpu-mxu-matrix-fhe-datapath.md`](tpu-mxu-matrix-fhe-datapath.md)) can run at all, and with 31-bit primes it
  is 16 MACs per product. That kernel is not built; this paragraph is an estimate from two measured rates, not a
  measurement.
- **The bus.** 8 GB/s up, 2.6 GB/s down. A datapath that returns to the host between operations is a bus
  benchmark.

## Open

- **Not ported:** the `GaloisBsgs` relinearization mode (orbit untwist with baby-step and giant-step keys). The
  device forward pass is `HybridR2` only.
- **Not measured:** the per-phase CPU baseline on the 32-core EPYC with this binary, and an idle-host CPU time
  for the whole forward pass on the GPU host.
- **Not built:** dispatches batched into one submission (the pass is 365 submissions); `ModUp` / `ModDown`
  fused into the transforms; on-device expansion of operand ciphertexts' `a` halves from their seed (they are
  uploaded); bit-packing the output on the device before download; the byte-decomposed int8 GEMM.
- Encryption, key generation and decryption stay on the CPU.

## Reproduce

```
cd crates/dark-pouw
tools/regenerate_spirv.sh --check
cargo build --release --bin c127_gpu_fhe_bench
./target/release/c127_gpu_fhe_bench --n 512 --k1 285 --rank 32 --json lora.json
./target/release/c127_gpu_fhe_bench --n 512 --json k8.json
```

`DPW_VK_DEVICE=<index>` selects a device; `VK_DRIVER_FILES=<icd json>` selects the driver. `--n 16` runs the whole
gate in about a second.
