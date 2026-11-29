# The C127 `ct x ct` datapath on an RX 6750 XT

`crates/dark-pouw/src/c127_gpu.rs` runs the homomorphic datapath of the C127 `ct x ct` scheme
(`src/c127_ctct_lora.rs`, [`c127-ctct-private-lora.md`](c127-ctct-private-lora.md)) as Vulkan compute kernels:
the RNS NTT, the `W`-slot transform, `ModUp`, the key inner product, `ModDown`, the whole `HybridR2`
relinearization and both stage tensors. The earlier RX 6750 XT result in this repository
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
| `gather.comp`, `gemm.comp` | The per-(prime, slot) modular GEMM of the stage tensors. A workgroup owns a 16 x 16 output tile and stages 96 contraction steps of its 16 left and 16 right operand rows in workgroup memory. | `tensor`, `tensor_rank` (`mod_gemm_abt`) |

Composed on the host in `c127_gpu.rs`: `fwd` / `inv` on `R2` and `RVec` layouts, `mod_up`, `mod_down`,
`ks_acc_r2key`, `relin_accumulate`, `relinearize`, `tensor`, `tensor_rank`. Outputs of the tensor kernels are in the
layout relinearization reads, so `tensor -> relinearize` chains without leaving the device.

### The three memory levers of Terrazzo (eprint 2026/1870)

- **Keys from a seed.** Only the `b` half of a key-switching key is uploaded. The `a` half is expanded on the
  device from the 32-byte seed, in one of two modes: *streamed* (re-expanded into a transient tile in every inner
  product, nothing kept) or *resident* (expanded once per key set and kept). Either way it never crosses the bus.
- **Tiling.** The NTT is tiled at the finest grain there is: a line never leaves workgroup memory between its
  first read and its last write. The key inner product takes a tile size in rows.
- **Decoded axes.** The secret key has no `Z`, so an `R2` ciphertext is `n` independent RLWE ciphertexts over `R`,
  one per `Z`-coefficient. `tensor_rank` uses that: the right operand's `b` enters with `Z` in coefficient form and
  only `r` of its `n` columns are computed.

What the measurements say about them is in "Where it stalls" below. Two of the three do not pay on this card.

## Bit-exact gate

`c127_gpu_fhe_bench` runs `c127_gpu::gate` before it times anything and exits non-zero on any differing word.
At `n = 512` (`N = 9,216`, 4,718,592 words per `R2` RNS component) the gate makes 98 comparisons over 410,980,864
words on a real stage-1 tensor ciphertext with real `HybridR2` keys:

- row and column NTT and INTT, the slot transform both ways, `fwd_r2` / `inv_r2`, the `RVec` layout, for all three
  primes and for 1, 2 and 8 lines per workgroup;
- seed expansion of every `(digit, prime)` of a key, and a tile starting mid-key;
- `mod_up`; the key inner product with whole-component tiles, 7-row tiles and resident `a`; `mod_down`;
  `relin_accumulate`; `relinearize`;
- `tensor` and `tensor_rank`.

All 98 are equal on both drivers that expose the card (AMDVLK 2025.Q2.1 and Mesa 24.2.8 RADV), which compile
the SPIR-V with different shader compilers. Run at `K_1 = 285`, rank 32 (the stage-1 shape of the `K = 5120` LoRA)
and at `K_1 = 32`, the tensor comparisons are equal as well.

Teeth: each mutation below must make the gate report a mismatch, and does. A gate that compared nothing, or
compared the device with itself, would pass all four.

| Mutation | Words differing |
|---|---:|
| One bit of one forward twiddle in the device table (prime 0, index 2) | 2,359,296 |
| One coefficient of the `s_Z` key's `b` half off by one on the device | 1 |
| One coefficient of `c_3` off by one before relinearization | 18,874,368 |
| One coefficient of an operand ciphertext off by one before the tensor | 1,024 |

## Measurements

Device: AMD Radeon RX 6750 XT (RDNA2, 12 GB GDDR6, 432 GB/s, 2,560 shader lanes at up to 2.6 GHz = 13.3 TFLOPS
single precision), AMDVLK 2025.Q2.1. Host: Intel Core i9-12900, 22 worker threads. `n = 512`. Every figure is the
minimum of 5 runs. Device time is the wall time of the driver call with every submission waited on; the CPU
column is the same function on the same inputs on the same host.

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
| `tensor`, `K_1 = 8` | 173.2 | 4.18 | 41 |
| `tensor`, `K_1 = 32` (stage-2 shape for rank 32) | 203.1 | 14.4 | 14.1 |
| `tensor_rank`, `K_1 = 285`, `r = 32` (stage-1 shape for `K = 5120`) | 374.4 | 69.6 | 5.4 |
| `tensor`, `K_1 = 285` | 802.1 | 131.7 | 6.1 |

The transform rows are means of 16 back-to-back runs: a lone 1 ms dispatch is timed while the card is still
raising its clocks and reads 0.9 to 2.0 ms. The CPU relinearization varied between 590 and 700 ms across
invocations on this host; 648 ms is the run the table comes from.

Kernel time inside one resident-`a` relinearization (32.0 ms, 84 dispatches): row NTT 8.1 ms and column NTT
8.0 ms (18 each), slot 4.1 ms (18), key inner product 5.9 ms (6), `ModUp` / `ModDown` pointwise steps 3.1 ms,
copy and add 2.5 ms. With streamed `a`, seed expansion adds 25.5 ms (12 expansions) and becomes the largest
single item.

RADV runs the same SPIR-V 25% slower on relinearization (40.0 ms resident, 60.3 ms streamed).

### Host to device and back

| Transfer | Bytes | ms | GB/s |
|---|---:|---:|---:|
| Upload a tensor ciphertext (4 components x 2 primes) | 302 MB | 36.6 | 8.3 |
| Download a relinearized ciphertext (2 x 2) | 151 MB | 57.7 | 2.6 |
| Upload the `b` halves of both `R2` keys, once per key set | 453 MB | 56.7 | 8.0 |
| ... plus expanding both `a` halves on the device (resident mode) | 0 | 33.3 | |
| Upload two operand ciphertexts, `K_1 = 285` | 168 MB | 18.7 | 9.0 |

A relinearization whose input and output both live on the host costs 36.6 + 32.0 + 57.7 = 126 ms, 5.1 times the
CPU, and three quarters of that is the bus. The download path is the slow one: the staging buffer is host-cached
memory and is cleared after every read. Chained on the device (`tensor -> relinearize -> ...`) only the final
result crosses back.

### Against the 32-core EPYC numbers already recorded

`validation/results/c127_ctct_lora.json` holds the end-to-end LoRA run (`K = 5120`, `r = 32`, `n = 512`) on an AMD
EPYC-Milan with 32 dedicated vCPU. Two of its stages are exactly functions measured here:

| Stage | EPYC ms (recorded range) | RX 6750 XT ms | Ratio |
|---|---:|---:|---:|
| Stage-1 tensor (`tensor_rank`, `K_1 = 285`, `r = 32`) | 660 - 804 | 69.6 | 9.5 - 11.6 |
| Stage-2 tensor (`tensor`, `K_1 = 32`) | 201 - 228 | 14.4 | 14 - 16 |

The recorded `HybridR2` `relin_extract` stage (1,856 - 1,860 ms) contains `relin_accumulate`, which is 48.5 ms
(streamed) here, or about 22 ms with resident `a` (32.0 ms less the `ModDown` pair and the adds; derived), but it also contains a column extraction and a rank-`r` `ModDown` that
are not ported, so no ratio is claimed for that stage. A per-phase CPU run of this benchmark on that machine
(`c127_gpu_fhe_bench --cpu-only`) is the missing row; see "Open".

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
- **Tensor GEMM: the int8 question.** `gemm.comp` sustains 8.8e10 54-bit multiply-accumulates per second
  (`1.08e10` MACs in 122 ms at `K_1 = 285`). The miner on this same card sustains 3.0e12 int8 MACs per second
  through the packed 4 x 8-bit dot product. A 54-bit product decomposed into 7 x 7 bytes is 49 int8 MACs, so a
  byte-decomposed GEMM has a ceiling of about 6e10 54-bit MACs per second before limb recombination: no better
  than the native-word kernel on RDNA2. The byte-decomposed form is what an int8 systolic array
  ([`tpu-mxu-matrix-fhe-datapath.md`](tpu-mxu-matrix-fhe-datapath.md)) can run at all, and with 31-bit primes it
  is 16 MACs per product and the comparison reverses. That kernel is not built; this paragraph is an estimate
  from two measured rates, not a measurement.
- **The bus.** 8 GB/s up, 2.6 GB/s down. A datapath that returns to the host between operations is a bus
  benchmark.

## Open

- **Not ported:** the rest of the LoRA forward pass. `relinearize_extract_rank` (column extraction and
  `ModDown` on `r` `R` elements), the `W` trace (`ks_acc_rkey` with `R`-sized keys and slot rotations),
  `relin_switch_out` (`ModDown` by `P q_1` and the `q_0 -> q_out` switch), and the `GaloisBsgs` relinearization
  mode. Until they are, there is no end-to-end encrypted LoRA forward pass on the device and no end-to-end number.
- **Not measured:** the per-phase CPU baseline on the 32-core EPYC with this binary (`--cpu-only`). The table
  above compares against the i9-12900 the card sits in, and against two recorded EPYC stage times.
- **Not built:** dispatches batched into one submission; `ModUp` / `ModDown` fused into the transforms;
  on-device expansion of operand ciphertexts' `a` halves from their seed (they are uploaded); the
  byte-decomposed int8 GEMM.
- Operand `a` halves, the output download and the 2.6 GB/s readback are in every host-resident figure above and
  are not optimized.

## Reproduce

```
cd crates/dark-pouw
tools/regenerate_spirv.sh --check
cargo build --release --bin c127_gpu_fhe_bench
./target/release/c127_gpu_fhe_bench --n 512 --json k8.json
./target/release/c127_gpu_fhe_bench --n 512 --tensor-only --k1 285 --rank 32 --json k285.json
./target/release/c127_gpu_fhe_bench --n 512 --tensor-only --k1 32 --rank 32 --json k32.json
```

`DPW_VK_DEVICE=<index>` selects a device; `VK_DRIVER_FILES=<icd json>` selects the driver. `--n 16` runs the whole
gate in under a second.
