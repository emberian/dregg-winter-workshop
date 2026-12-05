# Hardware specs for an FHE GPU-kernel cost model (RNS NTT, key-switch inner products, int8 byte-sliced modular GEMM)

Collected 2026-11-30. Rules: primary sources only (vendor product pages, datasheets, whitepapers, ISA/programming guides, cloud.google.com docs). Quotes are verbatim. **"derived"** = arithmetic on a published number (shown). **"secondary"** = not from a vendor spec; marked as such. **"not published"** = searched, not found in a primary source. Sparse numbers are labelled; every rate in the "dense" columns is dense.

## Summary table (per device / per GPU or chip)

| Device | Dense INT8 matrix | Dense FP8 matrix | FP32 vector | 32-bit int multiply (vector/SIMT) | Mem BW | Capacity | On-chip per CU/SM | LLC / L2 | CUs/SMs/cores | Boost clock |
|---|---|---|---|---|---|---|---|---|---|---|
| RX 6750 XT (RDNA2, gfx1031) | **no matrix unit**; `v_dot4_i32_i8` exists (vector). Rate **not published** by AMD (secondary/derived: 4 int8 MAC/lane/clk ⇒ 2560×8×2.6 GHz ≈ 53 TOPS) | none | 13.31 TFLOPs | not published by AMD (LLVM GFX10 model: see §1) | 432 GB/s | 12 GB GDDR6 | LDS 128 kB per WGP (=2 CUs), ≤64 kB per workgroup | 96 MB Infinity Cache | 40 CUs, 2560 SPs | 2600 MHz |
| MI300X (CDNA3, gfx942) | 2.6 POPs (2614.9 TOPs) | 2.61 PFLOPs | 163.4 TFLOPs | not published by AMD | 5.3 TB/s | 192 GB HBM3 | LDS 64 KB / CU | 256 MB Infinity Cache (LLC); 4 MB L2 per XCD | 304 CUs, 1216 Matrix Cores | 2100 MHz |
| MI355X (CDNA4, gfx950) | 5 POPs | 5 PFLOPs (OCP-FP8) | 157.3 TFLOPs | not published by AMD | 8 TB/s | 288 GB HBM3E | LDS 160 KB / CU | 256 MB Infinity Cache; 4 MB L2 per XCD | 256 CUs, 1024 Matrix Cores | 2400 MHz |
| B200 (Blackwell, CC 10.0) | 4.5 POPS (derived: HGX B200 72 POPS sparse ÷ 8 ÷ 2) | 4.5 PFLOPS (derived from HGX/DGX); chip max 5 PF dense (blog) | 75 TFLOPS (derived: HGX 600 ÷ 8) | 64 ops/clk/SM (FP32 = 128) → half rate; 32 for extended-precision | 8 TB/s | 180 GB (HGX/DGX) – 192 GB (chip max) | 228 KB smem/SM (227 KB/block), 256 KB unified L1/smem; TMEM 256 KB/SM (512 col × 128 lanes × 32 bit) | 126 MB L2 (stated for GB200) | SM count **not published** in sources found | not published |
| B300 / GB300 (Blackwell Ultra, CC 10.3) | **cut**: ≈0.19 POPS (HGX B300: 3 POPS sparse ÷ 8 ÷ 2) or ≈0.17 POPS (GB300 NVL72: 24 POPS sparse ÷ 72 ÷ 2); derived | 5 PF dense / 10 PF sparse | 75 TFLOPS (HGX ÷ 8) / 83 TFLOPS (NVL72 ÷ 72); derived | CC 10.3 not in NVIDIA throughput table → not published | 8 TB/s | 288 GB HBM3E | 228 KB smem/SM (227 KB/block), 256 KB unified; TMEM 256 KB/SM | not published ("Shared L2 cache") | up to 160 SMs, 640 Tensor Cores ("varies by SKU") | not published |
| TPU v6e (Trillium) | 1836 TOPs (INT8 on MXU: yes) | not listed | not published (VPU 128×8; no FP32 rate) | not published | 1638 GBps | 32 GB HBM | VMEM/CMEM not published | not published | 1 TensorCore, 2× 256×256 MXU | not published |
| TPU7x (Ironwood) | **not listed** — docs say INT8 is "TPU v5e and v6e"; Ironwood is "FP8" | 4614 TFLOPs (FP8) | not published | not published | 7380 GBps (≈7.37 TB/s) | 192 GiB HBM | VMEM size "a tunable parameter", not published; CMEM not mentioned | not published | 2 TensorCores, 4 SparseCores; 256×256 MXUs | not published |

## Per-device detail with verbatim quotes

### 1. AMD Radeon RX 6750 XT (RDNA2) — baseline
Source A: https://www.amd.com/en/products/graphics/desktops/radeon/6000-series/amd-radeon-rx-6750-xt.html
- "Compute Units | 40"; "Stream Processors | 2560"; "Base Frequency | 2150 MHz"; "Boost Frequency | Up to 2600 MHz"; "Game Frequency | 2495 MHz"
- "Peak Single Precision (FP32 Vector) Performance | 13.31 TFLOPs"; "Peak Half Precision (FP16 Vector) Performance | 26.62 TFLOPs" (13.31 = 2560 × 2 × 2.6 GHz)
- "AMD Infinity Cache Technology | 96 MB"; "Max Memory Size | 12 GB"; "Memory Type | GDDR6"; "Memory Interface | 192-bit"; "Memory Speed | Up to 18 Gbps"; "Memory Bandwidth | Up to 432 GB/s"; "Effective Memory Bandwidth | Up to 1326 GB/s"
- INT8 / INT4 TOPS: **not published** on the product page.

LDS: Source B (AMD RDNA architecture deck, GPUOpen): https://gpuopen.com/download/RDNA_Architecture_public.pdf — "LDS per workgroup processor ▪ 128 kB per workgroup processor … ▪ Up to 64 kB per workgroup ▪ Read / write / atomic throughput of up to 32 dwords per cycle". (RDNA1 deck; RDNA2 shares the WGP/LDS organisation — the RDNA2-specific statement is in the RDNA2 ISA guide, which I could not retrieve, see below.)

ISA / int8 dot / 32-bit multiply:
- `v_dot4_i32_i8`, `v_dot4_u32_u8`, `v_dot4c_i32_i8`, `v_mul_lo_u32`, `v_mul_hi_u32` are all in the RDNA2 (GFX10.3) instruction set: https://rocm.docs.amd.com/projects/llvm-project/en/latest/reference/AMDGPU/AMDGPUAsmGFX1030.html (AMD-hosted LLVM syntax reference). RX 6700 XT-class silicon is gfx1031 per https://llvm.org/docs/AMDGPUUsage.html ("gfx1031 … Radeon RX 6700 XT").
- **Rates are not published in any primary source I could obtain.** The RDNA2 ISA guide (https://www.amd.com/system/files/TechDocs/rdna2-shader-instruction-set-architecture.pdf) now redirects to a JS-only portal (docs.amd.com/v/u/en-US/rdna2-shader-instruction-set-architecture) and could not be fetched; from my knowledge the ISA guide describes semantics, not issue rates, so "quarter rate" for `v_mul_lo_u32` is **unconfirmed from AMD**.
- **secondary** (compiler cost model, AMD-maintained LLVM, https://github.com/llvm/llvm-project/blob/main/llvm/lib/Target/AMDGPU/SISchedule.td): `v_mul_lo_u32`/`v_mul_hi_u32` are `SchedRW = [WriteIntMul]`; gfx1031 uses `GFX10SpeedModel` where "The latency values are 1 / (operations / cycle). Add 1 stall cycle for VGPR read": `Write32Bit … 5`, `WriteIntMul … 8`, `WriteTrans32 … 10`. In the GCN models (`SIFullSpeedModel`/`SIQuarterSpeedModel`) `WriteIntMul` is 4 vs `Write32Bit` 1, i.e. quarter rate. This is a scheduling heuristic, not a hardware spec.
- **secondary/derived** dot4 throughput: if `v_dot4_i32_i8` issues at full rate (4 int8 MACs per lane per clock; not stated by AMD), 2560 lanes × 4 MAC × 2 ops × 2.6 GHz ≈ 53.2 TOPS. No AMD document found stating this.

### 2. AMD Instinct MI300X (CDNA3)
Source A: https://www.amd.com/en/products/accelerators/instinct/mi300/mi300x.html
- "Stream Processors | 19,456"; "Matrix Cores | 1216"; "Compute Units | 304"; "Peak Engine Clock | 2100 MHz"
- "Peak INT8 Performance | 2.6 POPs"; "Peak INT8 Performance with Structured Sparsity | 5.22 POPs"; footnote MI300-18: "2614.9 TOPs INT8 floating-point performance" (dense)
- "Peak Eight-bit Precision (FP8) Performance (E5M2, E4M3) | 2.61 PFLOPs"; sparse 5.22 PFLOPs
- "Peak Single Precision (FP32) Performance | 163.4 TFLOPs"; "Peak Single Precision Matrix (FP32) Performance | 163.4 TFLOPs"; "Peak Double Precision (FP64) Performance | 81.7 TFLOPs"; "Peak Double Precision Matrix (FP64) Performance | 163.4 TFLOPs"
- "Last Level Cache (LLC) | 256 MB"; "Dedicated Memory Size | 192 GB"; "Dedicated Memory Type | HBM3"; "Memory Interface | 8192-bit"; "Peak Memory Bandwidth | 5.3 TB/s" (MI300-05A: "5.325 TB/s (8,192 bits memory bus interface * 5.2 Gbps memory data rate/8)")

Source B (CDNA3 whitepaper): https://www.amd.com/content/dam/amd/en/documents/instinct-tech-docs/white-papers/amd-cdna-3-white-paper.pdf
- "The LDS in the AMD CDNA 3 compute units remain at 64KB similar to AMD CDNA 2 compute units."
- "The 38 CUs all share a 4MB L2 cache"; "a massive new 256MB AMD Infinity Cache™"
- Per-CU table: "Matrix INT8 4096 (FLOPS/clock/CU)" → 4096 × 304 × 2.1 GHz = 2614.9 TOPS.
- CDNA4 whitepaper (below) Table 1 gives MI300X "Vector FP32 256" FLOPS/clock/CU.
- 32-bit integer multiply rate: **not published** in the whitepaper or the CDNA ISA guides. **secondary** (LLVM `SIDPGFX942FullSpeedModel`): `WriteIntMul` = 1 (same cost as a full-rate 32-bit op) — heuristic only.

### 3. AMD Instinct MI355X (CDNA4)
Source A: https://www.amd.com/en/products/accelerators/instinct/mi350/mi355x.html
- "Stream Processors | 16,384"; "Matrix Cores | 1024"; "Compute Units | 256"; "Peak Engine Clock | 2400 MHz"
- "Peak INT8 Matrix Performance | 5 POPs"; "Peak INT8 Matrix Performance with Structured Sparsity | 10.1 POPs"
- "Peak Open Compute Project Eight-bit Precision Matrix (OCP-FP8) Performance (E5M2, E4M3) | 5 PFLOPs" (sparse 10.1); "MXFP8 … 5 PFLOPs"; "MXFP6 … 10.1 PFLOPs"; "MXFP4 … 10.1 PFLOPs"
- "Peak Single Precision (FP32) Performance | 157.3 TFLOPs"; "Peak Single Precision Matrix (FP32) Performance | 157.3 TFLOPs"; "Peak Double Precision (FP64) Performance | 78.6 TFLOPs"; "Peak Double Precision Matrix (FP64) Performance | 78.6 TFLOPs"
- "Last Level Cache (LLC) | 256 MB"; "Dedicated Memory Size | 288 GB"; "Dedicated Memory Type | HBM3E"; "Peak Memory Bandwidth | 8 TB/s"

Source B (CDNA4 whitepaper): https://www.amd.com/content/dam/amd/en/documents/instinct-tech-docs/white-papers/amd-cdna-4-architecture-whitepaper.pdf
- **LDS confirmed 160 KB**: "The LDS in the AMD CDNA 3 architecture and prior generations was a directly addressed structure with 32 banks, each containing 512 entries for 32-bits of data – a total of 64KB of data. … The LDS in the AMD CDNA 4 architecture is 160KB – more than doubling the capacity by increasing the number of banks and also doubles the read bandwidth to 256 bytes per clock."
- Table 1 (FLOPS/clock/CU, MI300X → MI355X): "Vector FP32 256 → 256"; "Matrix FP64 256 → 128"; "Matrix INT8 | INT8 Sparsity 4096 → 8192"; "2.6 POPs | 5.2 POPs → 5.0 POPs | 10 POPs". (Note: the "8192" is the dense per-CU INT8 rate for MI355X; 8192 × 256 × 2.4 GHz = 5.03 POPS.)
- "L1 CACHE 32 KiB"; "L2 CACHE 4MB" (per XCD, "shared 4MB, 16-way set-associative L2 cache that services all of the CUs in the XCD"); "AMD INFINITY CACHE™ 256MB"; "MEMORY BANDWIDTH (PEAK) up to 8.0 TB/sec"
- Cross-check, ROCm arch table https://rocm.docs.amd.com/en/latest/reference/gpu-arch-specs.html: MI355X "LDS (KiB) 160", "L2 Cache (MiB) 32 (4 per XCD)", "L3 Cache (MiB) 256", "Compute Units 256 (32 per XCD)", "VGPR File (KiB) 512"; MI300X "LDS (KiB) 64", "304 (38 per XCD)", L3 256, L2 "32 (4 per XCD)".
- 32-bit integer multiply rate: **not published**. **secondary** (LLVM `SIDPGFX950FullSpeedModel`): `WriteIntMul` = 1.

### 4. NVIDIA B200 (Blackwell, compute capability 10.0)
Per-GPU tensor rates are published only at system level; per-GPU = system ÷ 8 (derived).
- HGX page https://www.nvidia.com/en-us/data-center/hgx/ (columns HGX B300 | HGX B200): "INT8 Tensor Core² | 3 POPS | 72 POPS"; "FP8/FP6 Tensor Core² | 72 PFLOPS | 72 PFLOPS"; "FP32 | 600 TFLOPS | 600 TFLOPS"; "FP64/FP64 Tensor Core | 10 TFLOPS | 296 TFLOPS"; "Total Memory | 2.1 TB | 1.4 TB". Footnote: "2. Specification in Sparse. Dense is ½ sparse spec shown."
  → B200 dense INT8 = 72/8/2 = **4.5 POPS**; dense FP8 = 4.5 PFLOPS; FP32 = 75 TFLOPS; FP64 = 37 TFLOPS (derived). AMD's MI355X page quotes the same B200 SXM5 "FP32 (Vector) 75", "FP64 (Vector) 37", "Memory Capacity 180 GB", "Memory Bandwidth 7.7 TB/s" (competitor figures, i.e. secondary for NVIDIA).
- DGX B200 https://nvidia.com/en-us/data-center/dgx-b200: "8x NVIDIA Blackwell GPUs"; "1,440 GB total, 64 TB/s HBM3e bandwidth" (→ 180 GB, 8 TB/s per GPU); "FP8 Tensor Core: 72 PFLOPS**" with "**Specification shown in sparse. Dense performance is ½ sparse spec shown."
- Blackwell Ultra blog https://developer.nvidia.com/blog/inside-nvidia-blackwell-ultra-the-chip-powering-the-ai-factory-era/ Table 2 (Hopper | Blackwell | Blackwell Ultra): "FP8 dense | sparse performance | 2 | 4 PetaFLOPS | 5 | 10 PetaFLOPS | 5 | 10 PetaFLOPS"; "Max HBM capacity | … | 192 GB HBM3E | 288 GB HBM3E"; "Max HBM bandwidth | … | 8 TB/s | 8 TB/s". (Chip-max Blackwell = GB200-class SKU; HGX/DGX B200 SKU works out to 4.5 PF dense FP8, 180 GB.)
- Shared memory, https://docs.nvidia.com/cuda/blackwell-tuning-guide/index.html: "For devices of compute capability 10.0 shared memory capacity per SM is 228 KB."; "the maximum shared memory per thread block is 227 KB"; "the maximum capacity of the combined L1 cache, texture cache, and shared memory of 256 KB"; "The register file size is 64K 32-bit registers per SM."; L2: "The NVIDIA GB200 GPU increases the L2 cache capacity to 126 MB."
  Confirmed by https://docs.nvidia.com/cuda/cuda-programming-guide/05-appendices/compute-capabilities.html Table 35: "10.0 | 256 | 0, 8, 16, 32, 64, 100, 132, 164, 196, 228" (Unified Data Cache KB | SMEM capacity sizes KB).
- Tensor Memory, PTX ISA https://docs.nvidia.com/cuda/parallel-thread-execution/index.html §9.7.18.1: "On architecture sm_100a / sm_100f , the 5 th generation TensorCore's Tensor Memory has a two-dimensional structure of 512 columns and 128 rows per CTA, with each cell being 32-bits in size." → 256 KB/SM (derived; the Blackwell Ultra blog states "256 KB of Tensor Memory (TMEM)" per SM explicitly).
- 32-bit integer multiply, CUDA C Programming Guide 12.9 §"Arithmetic Instructions" (throughput "in number of operations per clock cycle per multiprocessor"), https://docs.nvidia.com/cuda/archive/12.9.0/cuda-c-programming-guide/index.html: CC 10.0 column — "32-bit floating-point add, multiply, multiply-add: 128"; "32-bit integer multiply, multiply-add, extended-precision multiply-add: 64⁶" with footnote "6 32 for extended-precision"; "32-bit integer add, extended-precision add, subtract …: 64"; "32-bit integer shift: 64"; "64-bit floating-point add, multiply, multiply-add: 64". So IMAD is **half the FP32 rate**, extended-precision IMAD (`mad.hi`/carry chains) **quarter**.
- Tensor-core INT8 present on 10.0: compute-capabilities Table 36 row "10.0 | FP64 Yes | TF32 Yes | BF16 Yes | FP16 Yes | FP8 Yes | FP6 Yes | FP4 Yes | INT8 Yes | INT4 —".
- SM count, boost clock: **not published** in NVIDIA sources found (148 SMs is a widely cited secondary figure).

### 5. NVIDIA B300 / GB300 (Blackwell Ultra, compute capability 10.3)
- CC mapping, https://developer.nvidia.com/cuda-gpus: "10.3 NVIDIA GB300 NVIDIA B300 NVIDIA GB300 (DGX Station)".
- **INT8 / FP64 cut — primary NVIDIA numbers:**
  - HGX page (above): "INT8 Tensor Core² | 3 POPS [HGX B300] | 72 POPS [HGX B200]" (sparse; "Dense is ½ sparse") and "FP64/FP64 Tensor Core | 10 TFLOPS | 296 TFLOPS". Per GPU (derived): INT8 ≈ 0.1875 POPS dense (vs 4.5 on B200, ~24× lower); FP64 ≈ 1.25 TFLOPS (vs 37).
  - GB300 NVL72, https://www.nvidia.com/en-us/data-center/gb300-nvl72/: "INT8 Tensor Core | 24 POPS"; "FP64 / FP64 Tensor Core | 100 TFLOPS"; "FP32 | 6 PFLOPS"; "FP8/FP6 Tensor Core | 720 PFLOPS"; "GPU Memory | Bandwidth | 20 TB | Up to 576 TB/s"; footnote "1. All Tensor Core specifications are with sparsity unless otherwise noted." Per GPU (÷72, derived): INT8 0.333 POPS sparse → ≈0.167 POPS dense; FP64 ≈ 1.39 TFLOPS; FP32 ≈ 83 TFLOPS; 8 TB/s.
  - Note the two NVIDIA pages disagree slightly per GPU (HGX 0.375 vs NVL72 0.333 POPS sparse) — different SKUs/power; both show the cut. A Spanish-language NVIDIA HGX page reportedly shows "2 POPS" for HGX B300 (secondary report, not verified).
  - The Blackwell Ultra technical blog does **not** state INT8 or FP64 rates or mention the cut explicitly.
  - PTX ISA (link above), `tcgen05.mma`: "Qualifier .kind::i8 is supported on following architectures: sm_100a sm_101a (Renamed to sm_110a from PTX ISA version 9.0) sm_110a" — **sm_103a (B300) is not listed** for the tcgen05 INT8 MMA kind (and family-specific `sm_100f` support is "except .kind::i8"). So on B300 the 5th-gen tensor-core INT8 path is absent at the PTX level; the residual ~0.19 POPS is presumably a legacy path (inference, not stated by NVIDIA). CUDA guide Table 36 nevertheless marks "10.3 | FP64 — | … | INT8 Yes" (FP64 tensor removed, INT8 listed as an input type).
- Blackwell Ultra blog (link above): "160 Streaming Multiprocessors (SMs) organized into eight Graphics Processing Clusters (GPCs) in the full GPU implementation"; "Available SM count and HBM capacity varies by SKU."; "640 fifth-generation Tensor Cores with 15 PetaFLOPS dense NVFP4 compute"; "256 KB of Tensor Memory (TMEM) for warp-synchronous storage of intermediate results"; "Shared L2 cache with fully coherent memory accesses" (size not given); "With 288 GB of HBM3e per GPU"; "Bandwidth: 8 TB/s per GPU"; FP8 "5 | 10 PetaFLOPS" dense|sparse; "Max power (TGP) | … Up to 1,400W".
- Shared memory: compute-capabilities page Table 34/35: "10.3 | 256 | 0, 8, …, 196, 228" → 228 KB/SM, 227 KB/block, 256 KB unified.
- 32-bit integer multiply: CC 10.3 is not a column in NVIDIA's arithmetic-throughput table → **not published** (10.0 value is 64 ops/clk/SM).
- L2 size, boost clock: **not published**.

### 6. Google TPU v6e (Trillium)
Source: https://docs.cloud.google.com/tpu/docs/v6e (cloud.google.com/tpu/docs/v6e redirects here)
- "Peak compute per chip (BF16) 918 TFLOPs"; "Peak compute per chip (INT8) 1836 TOPs"; "HBM capacity per chip 32 GB"; "HBM bandwidth per chip 1638 GBps"; "usable HBM is 31.25 GiB out of 32 GiB of physical HBM per chip."
- "Each v6e chip contains one TensorCore"; "Each TensorCore contains two 256x256 matrix-multiply units (MXU)"; "a 128x8 vector processing unit (VPU) with 128 lanes x 8 sublanes".
- INT8 on MXU: yes — https://docs.cloud.google.com/tpu/docs/system-architecture-tpu-vm: "8-bit integer on TPU v5e and v6e."; "Each 256 x 256 MXU (TPU v6e and TPU7x)" performs "128K bfloat16 multiply-accumulate operations per cycle"; "accumulations are performed in FP32 number format."
- FP8, FP32 vector, INT32 vector rate, clock, VMEM/CMEM size: **not published**.

### 7. Google TPU7x (Ironwood)
Source: https://docs.cloud.google.com/tpu/docs/tpu7x
- "Peak compute per chip (BF16) (TFLOPs) 2307"; "Peak compute per chip (FP8) (TFLOPs) 4614"; "HBM capacity per chip (GiB) 192"; "HBM bandwidth per chip (GBps) 7380" ("approximately 7.37 TB/s"); "Number of TensorCores per chip 2"; "Number of SparseCores per chip 4"; VMEM described as "a smaller, on-chip SRAM" whose size is "a tunable parameter" (no capacity given). **No INT8 figure on the page.**
- Data types, https://docs.cloud.google.com/tpu/docs/system-architecture-tpu-vm: "8-bit integer on TPU v5e and v6e." / "FP8 on TPU v5p and TPU7x." → Google documents **FP8 only** (no INT8) on the Ironwood MXU.
- Google blog https://blog.google/products/google-cloud/ironwood-tpu-age-of-inference/: "Each individual chip boasts peak compute of 4,614 TFLOPs."; "FP8 peak TFlops emulated for v4 and v5p, but natively supported for Ironwood."; "Ironwood offers 192 GB per chip, 6x that of Trillium"; "reaching 7.37 TB/s per chip, 4.5x of Trillium's". INT8 not mentioned.
- FP32 vector, INT32 rate, clock, VMEM/CMEM capacity: **not published**.

## Notes for the cost model
- Dense int8 matrix throughput spread: MI355X 5.0 POPS ≈ B200 4.5 POPS > MI300X 2.6 > TPU v6e 1.84 ≫ B300 ~0.19 ≫ RX 6750 XT (no matrix unit; ~53 TOPS via dot4 is unconfirmed). Ironwood has no documented INT8 MXU mode, so a byte-sliced int8 GEMM there would have to go through FP8 (exactness of 8×8-bit products in FP8 is not given — e4m3 has a 3-bit mantissa, so int8 operands are not exactly representable) or BF16 (8-bit mantissa: int8 inputs exact, 918 / 2307 TFLOPs).
- Only NVIDIA publishes a 32-bit integer multiply rate (CC 10.0: 64/clk/SM, ½ FP32; extended-precision 32/clk/SM). AMD and Google do not; the AMD numbers above come from the LLVM scheduling model and are secondary.

## Sources
- AMD RX 6750 XT: https://www.amd.com/en/products/graphics/desktops/radeon/6000-series/amd-radeon-rx-6750-xt.html
- AMD RDNA architecture deck (LDS): https://gpuopen.com/download/RDNA_Architecture_public.pdf
- RDNA2 ISA guide (not retrievable; redirects to docs.amd.com portal): https://www.amd.com/system/files/TechDocs/rdna2-shader-instruction-set-architecture.pdf
- RDNA2 instruction syntax (AMD-hosted LLVM): https://rocm.docs.amd.com/projects/llvm-project/en/latest/reference/AMDGPU/AMDGPUAsmGFX1030.html
- LLVM AMDGPUUsage (gfx1031 ↔ RX 6700 XT): https://llvm.org/docs/AMDGPUUsage.html
- LLVM AMDGPU scheduling model (secondary): https://github.com/llvm/llvm-project/blob/main/llvm/lib/Target/AMDGPU/SISchedule.td , https://github.com/llvm/llvm-project/blob/main/llvm/lib/Target/AMDGPU/GCNProcessors.td
- AMD MI300X: https://www.amd.com/en/products/accelerators/instinct/mi300/mi300x.html
- AMD CDNA3 whitepaper: https://www.amd.com/content/dam/amd/en/documents/instinct-tech-docs/white-papers/amd-cdna-3-white-paper.pdf
- AMD MI355X: https://www.amd.com/en/products/accelerators/instinct/mi350/mi355x.html
- AMD CDNA4 whitepaper: https://www.amd.com/content/dam/amd/en/documents/instinct-tech-docs/white-papers/amd-cdna-4-architecture-whitepaper.pdf
- ROCm GPU arch specs: https://rocm.docs.amd.com/en/latest/reference/gpu-arch-specs.html
- NVIDIA HGX: https://www.nvidia.com/en-us/data-center/hgx/
- NVIDIA DGX B200: https://nvidia.com/en-us/data-center/dgx-b200
- NVIDIA DGX B300: https://www.nvidia.com/en-eu/data-center/dgx-b300.md
- NVIDIA GB300 NVL72: https://www.nvidia.com/en-us/data-center/gb300-nvl72/
- NVIDIA Blackwell Ultra blog: https://developer.nvidia.com/blog/inside-nvidia-blackwell-ultra-the-chip-powering-the-ai-factory-era/
- NVIDIA Blackwell tuning guide: https://docs.nvidia.com/cuda/blackwell-tuning-guide/index.html
- CUDA compute capabilities (smem tables, tensor-core types): https://docs.nvidia.com/cuda/cuda-programming-guide/05-appendices/compute-capabilities.html
- CUDA C Programming Guide 12.9 (arithmetic throughput): https://docs.nvidia.com/cuda/archive/12.9.0/cuda-c-programming-guide/index.html
- PTX ISA (TMEM, tcgen05 .kind::i8 targets): https://docs.nvidia.com/cuda/parallel-thread-execution/index.html
- CUDA GPUs (CC mapping): https://developer.nvidia.com/cuda-gpus
- Google TPU v6e: https://docs.cloud.google.com/tpu/docs/v6e
- Google TPU7x: https://docs.cloud.google.com/tpu/docs/tpu7x
- Google TPU system architecture: https://docs.cloud.google.com/tpu/docs/system-architecture-tpu-vm
- Google Ironwood blog: https://blog.google/products/google-cloud/ironwood-tpu-age-of-inference/
