# Routing-First Open-PDK ASIC & FPGA Architecture vs. Commercial FHE Silicon

**Companion executable model:** [`spikes/systolic_tile_wire_model.py`](../spikes/systolic_tile_wire_model.py) (zero-dependency Python 3 physical-architecture calculator; `python3 spikes/systolic_tile_wire_model.py` exits `0`).

---

## Executive Summary

1. **Why First-Generation FHE Silicon Hits a Physical Wire Wall:** Nearly every published CKKS/BGV/TFHE hardware accelerator inherits standard vector-slot RLWE over monolithic power-of-two rings $\mathbb{Z}_Q[X]/(X^N + 1)$ with $N \in \{2^{13}, \dots, 2^{16}\}$. That algebraic commitment forces three physical bottlenecks onto silicon:
   - **Chip-spanning permutation crossbars ($p \approx 0.72\text{--}0.85$ Rent exponent):** High-throughput radix-$R$ Number Theoretic Transforms (NTTs), bit-reversal transposes, and Galois slot-rotation Beneš networks ($\psi_d : X \mapsto X^{5^d}$) require $\Omega(W_{\text{ways}} \cdot b)$ global wires across the die bisection. When moving from 130 nm to 7 nm, logic gate area shrinks by $124\times$ so compute-tile side length $\sqrt{A}$ shrinks by $11.15\times$, whereas minimum metal pitch shrinks by only $\sim 11.7\times$ (`420 nm` $\to$ `36 nm`). Consequently, wire demand per micron of tile perimeter **diverges linearly with array side $M$**—reaching **$395\%$ of `ASAP7` 7 nm's entire usable M2–M7 metal supply** (`164.9` vs. `41.75 tracks/µm`) if `4,096` PEs are placed at compute pitch.
   - **100–588 MB evaluation-key caches:** Computing an $n \times n$ matrix-vector or matrix-matrix product via vector-slot rotations requires $O(\sqrt{n})$ Baby-Step Giant-Step (BSGS) rotations, streaming tens to hundreds of gigabytes of evaluation keys (`100+ GB` per ResNet-20 inference in Osiris). Simulated ASICs assumed `198–588 MB` of on-die SRAM; when Intel taped out **HERACLES** in Intel 3 CMOS (ISSCC 2026, `197 mm²`), reticle and yield limits capped total on-die SRAM at **`73 MB`** (`64 MB` scratchpad + `9 MB` register files)—$3\times$ to $8\times$ smaller than academic simulations assumed.
   - **Internal tap bandwidth precludes external `vFHE` proving:** RTL inspection of Zama's open-source HPU (`ntt_core_gf64` / `ntt_acc_modsw`) shows post-INTT ciphertext intermediates flowing at **`409.6 GB/s`** (`128 × 64b @ 400 MHz`, `NTT_OP_W = 66` bits)—$16\times$ the host AXI budget and half of Alveo V80's HBM2e bandwidth. Verifiable FHE (`vFHE`) cannot export full intermediate witnesses off-chip; folding must occur **in-place inside the datapath**.

2. **Pre-P&R (`<10 s`) Architectural Reflex Gates Cure the EDA Knob-Tuning Trap:** Postmortems of real open-PDK and FPGA runs (`qsag-chip` and `fhegg-rtl`) show why automated hardware workflows stall for hours tuning OpenROAD global-routing adjustments on unroutable netlists (`518,519` iteration-0 DRC violations on `Nangate45`, `-140.72 ns` post-CTS slack on `Sky130`, `123,895 / 83,640` LUT4 overflow on `ECP5-85F`, and $O(n^{2.4})$ flat gate-level evaluation). Section 2 formalizes **six `<10 s` synthesis-time invariants (`INV-1`–`INV-6`)** that reject wire-starved topologies immediately after Yosys elaboration and point directly to the algebraic bottleneck.

3. **Co-Designed Nearest-Neighbor Systolic `Riesel-61` ($p_{61} = 2^{61} - 2^{54} + 1$) Unified Tile:** Replacing vector-slot RLWE with Gentry–Lee multivariate matrix rings $R'_{p_{61}} = \mathbb{Z}_{p_{61}}[i][X, Y, W]/\langle X^n - i, Y^n - i, \Phi_{127}(W)\rangle$ (`2025/1935`) collapses homomorphic matrix multiplication, small-$N'$ 3D transforms, Osiris limb-interleaved basis conversion (`BConv`), HAWK Fixed-Word Key Decomposition Switching (`FW-KDS`), `Matrix-HSS` share GEMMs, and producer-consumer `EinSumcheck` folding onto **one strictly planar N/S/E/W 2D systolic array**:
   - **Exact zero-multiplier $122$-bit reduction:** Using the telescoping congruence $2^{61+7j} \equiv 2^{54} - \sum_{m=0}^j 2^{7m} \pmod{p_{61}}$, nine 11-bit suffix sums pack into **two zero-gate wire concatenations** (`D_even`, `D_odd` at 14-bit non-overlapping offsets) plus a single constant-time 3-way canonical multiplexer (`0` DSPs for modular reduction; verified across `19,265` boundary and random $122$-bit products). A 7-bit accumulator guard band (`acc[67:0]`) enables **128-deep lazy MAC accumulation** before firing a single reduction.
   - **Scale-invariant wire congestion (`6.65%` on `ASAP7`, `8.43%` on `IHP SG13G2`, `14.6%` SLL on `AWS F2`):** Each PE boundary carries exactly `138` unidirectional registered wires. Across an $M \times M$ array, bisection demand ($138 M$) and perimeter ($L_{\text{PE}} M$) both scale linearly in $M$, pinning wire density at $138 / L_{\text{PE}}$ (`p_eff ≈ 0.44–0.45`) regardless of array scale.
   - **On-tile PRG `a`-polynomial expansion (`-50.0%` off-chip KSK traffic, `99.22%` single-draw hit rate):** Because $p_{61} / 2^{61} = 127/128 = 99.21875\%$, lightweight column-header stream engines (`ChaCha12` / `AES-256-CTR`) expand public RLWE/KSK $a$-polynomials at full systolic line rate, cutting off-chip KSK bandwidth in half (`0.0%` HBM stall across all modeled targets).

---

## 1. Commercial & Academic FHE Silicon Scorecard

Table 1 compiles measured silicon, deployed FPGA accelerators, and simulated academic ASIC baselines from primary publications, separating **fabricated/deployed hardware** from **architectural simulations** and identifying each design's physical bottleneck.

### Table 1: Ground-Truth FHE & Commodity-Matrix Silicon Scorecard

| System / Venue | Status | Node / Device | Clock | On-Chip SRAM | Off-Chip BW | Area / FPGA Resources | Power | Reported Throughput / Latency | Physical Achilles' Heel |
| :--- | :--- | :--- | :---: | :---: | :---: | :--- | :---: | :--- | :--- |
| **Intel HERACLES** (ISSCC 2026) | **Fabbed Silicon** | Intel 3 FinFET CMOS | `1.20 GHz` (`0.75 V`) | **`73 MB`** (`64 MB` SP + `9 MB` RF) | `819 GB/s` (`2×24 GB` HBM3) | **`197.0 mm²`** (`8×8` mesh of 64 tile-pairs, `8,192`-way 32b SIMD) | Liquid-cooled pkg (~150–250 W class) | `29.49 TOPS`; `39 µs` 64K NTT (`1,074–5,547×` vs. 24c Xeon) | `512-byte` (`4,096-bit`) 2D mesh NoC (`9.6 TB/s`) + global Cooley–Tukey NTT butterflies force `197 mm²` die while real yield caps SRAM at `1/3–1/8` of simulated ASICs, leaving KSK streaming HBM-bound on deep rotations. |
| **Cornami Mx2** (`FracTLcore`, `2510.16025`) | **Fabbed Silicon** | TSMC `16 nm` | ~`1.0–1.25 GHz` | Distributed core SRAM | `256–512 GB/s` (`8 GB` HBM2) | `2,048` FractalCores / chip (`Mx8` = 4 chips) | **`125 W`** TDP | Dataflow TFHE (`CGGI`) & CKKS pipeline | Coarse operator footprint: `2510.16025` Table 5 reports `500+` FractalCores per CKKS operator, spilling graphs across multi-chip `Mx8` boards at `50%` manual PBS+KS placement occupancy. |
| **Niobium Microsystems** (DPRIVE spinout) | **Fabbed Silicon** | Samsung `8 nm` | ~`1.0 GHz` class | Multi-MB scratchpad | High-BW DDR/HBM | Multi-tile RNS/NTT SoC | Slot-cooled PCIe class | Targets `1,000–5,000×` vs. CPU on BGV/CKKS | Vector-slot RLWE RNS datapath still pays full $N = 2^{15}\dots 2^{16}$ NTT & Galois key-switching movement on matrix workloads. |
| **Belfort Velox** (Mar 2026, ex-FPT) | **Deployed FPGA** | AMD Alveo **V80** (`7 nm` Versal HBM) | **`300 MHz`** | ~`55 MB` BRAM+URAM | `819 GB/s` (`32 GB` HBM2e) | `xcv80` (`10,848` DSP58, `2.57M` LUTs; `$9.5k` card) | ~`150–190 W` | **`>3×` U55C FPT** (~`85k–100k` TFHE PBS/s) | Fixed-function streaming TFHE blind-rotation FFT (`N=1024/2048`); boolean gate-by-gate ciphertext expansion (`~16–32 KB/bit`) bottlenecks wide linear algebra (`int8` mul = 14 gate levels). |
| **Zama HPU** (Open Apache-2.0 RTL) | **Deployed FPGA** | AMD Alveo **V80** (ported from U55C/VU47P) | **`350–400 MHz`** | BRAM/URAM streaming FIFOs | `819 GB/s` HBM2e | `162 kLOC` SV; `0` hardVersal DSP/BRAM macros | ~`150 W` | **`14,221 PBS/s`** (`28.80 MB` intermed./PBS) | `ntt_core_gf64` uses barrel-shift Goldilocks twiddles (`0` multipliers, non-portable to general primes) over $\mathbb{Z}/2^{64}\mathbb{Z}$; SLR crossings lack `ready` backpressure; `409.6 GB/s` internal tap is `16×` AXI budget. |
| **Xu et al. Adaptive KLSS-HKS** (`2609.09423`, Sep 2026) | **Deployed FPGA** | AMD Alveo **U280** (`16 nm` UltraScale+) | **`300 MHz`** | **`43 MB`** (`3,712` BRAM `[92%]` + `800` URAM `[83%]`) | `460 GB/s` (`8 GB` HBM2) | `8,704` DSP48E2 `[96%]`, `1,108k` LUT `[85%]` (`194k` LUT in Permute!) | ~`100–125 W` | `50.1 ms` CKKS Boot; `1.31 s` RN-20; `763` Mult/s; `793` Rot/s | Explicitly forced to cap spatial butterfly permute unit at **256-way** width (`194k` LUTs) instead of 512-way because inter-SLR routing congestion collapses Fmax. |
| **CraterLake** (ISCA 2022) | *Simulation* | `14/12 nm` (`7 nm` scaled in †) | `2.0 GHz` (`1.0 GHz`†) | **`256 MB`** | `1,000 GB/s` HBM2e | `472.3 mm²` (`222.7 mm²`†; `122k` 28b mults) | `317 W` (`169.7 W`†) | Sub-second RN-20; `~4.5 ms` Boot | 28-bit limbs force multi-word scaling in deep CKKS; `2,048`-way global transpose/NTT crossbar assumes optimistic wire overhead that does not survive detailed FinFET P&R at `2 GHz`. |
| **BTS** (ISCA 2022) | *Simulation* | `7 nm` | `1.2 GHz` | **`512 MB`** | `1,000 GB/s` HBM | **`373.6 mm²`** (`8,192` 64b mults) | `163.2 W` | Early CKKS Boot (~`22 ms` norm.) | Half a gigabyte (`512 MB`) of on-die SRAM exceeds commercial single-reticle yield limits (`2.6×` larger than HERACLES's entire die just for memory+NoC). |
| **SHARP** (ISCA 2023) | *Simulation* | `7 nm` | `1.0 GHz` | **`198 MB`** | `1,000 GB/s` HBM | **`178.8 mm²`** (`35,776` 36b mults) | `94.7 W` | `~3.1 ms` Boot; `~98 ms` RN-20 | Minimum key-switching (`MKS`) conflicts with BSGS double hoisting, limiting HBM bandwidth scaling (`1.07×` speedup from `1→2 TB/s` in ARK/SHARP family); `198 MB` SRAM still dominates area. |
| **HAWK** (MICRO 2025) | *Simulation* | `7 nm` | `1.0 GHz` | **`212 MB`** (`+14 MB` vs. SHARP) | `1,000 GB/s` HBM | **`~186.0 mm²`** (`+4%` vs. SHARP; `FW-KDS` + `Half-RConv`) | ~`98 W` | `1.45×` Boot & `1.32×` RN-20 over SHARP | **Key algorithmic win (`FW-KDS` cuts KDS compute/mem by up to `58%`)**, but still bound to vector-slot CKKS (`212 MB` SRAM + global NTT/automorphism crossbars). |
| **Osiris** (ACM TACO 2026) | *Simulation* | `7 nm` (scaled from `28 nm`) | `1.0 GHz` | **`210 MB`** (`184 MB` + `26 MB` MDC) | `1,000–2,000 GB/s` | **`246.9 mm²`** (`83.0` SRAM + `75.8` MDC I/NTT + `18.4` BConv + `22.5` wire) | `116.0 W` | **`2.70 ms`** (`1.89 ms`@2TB/s) Boot; **`92.4 ms`** (`68.5 ms`) RN-20 | **Key architectural win (round-robin limb interleaving)**, yet `N=2^{16}` MDC I/NTT buffers still burn **`75.8 mm²` (`30.7%` of die)** + Beneš permute + `13.9–35%` BSGS rotation-key DRAM stalls. |
| **CROSS + MORPH** (HPCA'26 / DAC'26) | **Deployed AI ASIC** | Google **TPU v6e** (`4 nm` class) | ~`1.5 GHz` class | `VReg` (`8×128` 32b) + `VMEM` (`~100 MB`) | `1,600 GB/s` HBM | Existing cloud MXU (`1,840 TOPS` INT8) + VPU | Cloud slice | `1.43×` A100 NTT; `451×` perf/W vs. CPU OpenFHE; `10×` V100 ZKP | `Big-T` XLU shuffle/transpose cliff: fine-grained sub-`4 KB` permutations slow TPUs by `30×` unless reformulated into dense `8×128×128` GEMMs (`3/5-step` layout-stationary NTT & RNS-lazy MXU). |
| **This Work (`Systolic p61`)** | **Executable Physical Model** | **`ASAP7` (`7 nm`)** / **`AWS F2`** / **`IHP 130 nm`** | **`1.0 GHz`** / `300 MHz` / `125 MHz` | **`32 MiB`** / `31.2 MiB` / `0.25 MiB` | `1,024` / `380` / `6.4 GB/s` | **`44.9 mm²`** (`4,096` PEs) / `576` PEs (`76.6%` DSP) / **`33.3 mm²`** (`64` PEs) | **`31.1 W`** / `91.5 W` / `0.66 W` | **`78.5–136.5 Gbps`** `ct×pt`; **`12.5–17.3 Gbps`** `ct×ct`; **`0.94–1.37 Tbps`** HSS | Optimized specifically for matrix/linear-algebra dominated FHE, HSS & `vFHE`; unstructured scalar lookup workloads still require MPC/PBS boundaries. |

### Why Global Crossbars and 200+ MB KSK Caches Fail P&R Scaling

In a standard radix-$R$ spatial NTT or Galois permutation unit of width $W_{\text{ways}}$ and word size $b = 64$ bits, every butterfly stage above stride $W_{\text{ways}}/2$ routes $W_{\text{ways}} \cdot b$ forward wires and $W_{\text{ways}} \cdot b$ return/transpose wires across the mid-chip cut ($B_{\text{global}} = 128\,W_{\text{ways}}$ wires). If $W_{\text{ways}} = M^2$ PEs are tiled in an $M \times M$ square of side $L_{\text{core}} = M \cdot L_{\text{PE}}$, the bisection wire density per micron is:

$$\rho_{\text{global}}(M) = \frac{128\,M^2}{M \cdot L_{\text{PE}}} = \frac{128\,M}{L_{\text{PE}}} \;\;\propto\;\; M \quad (\text{diverges linearly with array side } M),$$

whereas a strictly nearest-neighbor N/S/E/W systolic array with $w_{\text{PE}} = 138$ wires per PE boundary has bisection wire density:

$$\rho_{\text{systolic}}(M) = \frac{138\,M}{M \cdot L_{\text{PE}}} = \frac{138}{L_{\text{PE}}} \;\;\propto\;\; M^0 \quad (\text{strictly invariant in } M).$$

Output from [`systolic_tile_wire_model.py`](../spikes/systolic_tile_wire_model.py) (§2) quantifies this divergence across all three OpenROAD PDKs:

- **`Sky130 HD` (`130 nm`, 5-metal stack, only `met3` horizontal signal $\implies$ `1.03` usable tracks/µm):** Even a modest `8×8` (`64`-way) global butterfly demands `2.40 tracks/µm` (**`232.7%` congestion — physically unroutable**), whereas the `8×8` `p61` systolic tile demands `0.323 tracks/µm` (**`31.37%` utilization**).
- **`IHP SG13G2` (`130 nm`, 7-metal stack, `Metal2..Metal5` signal + `TopMetal1/2` PDN $\implies$ `2.92` usable tracks/µm):** `8×8` `p61` systolic tile uses **`0.246 tracks/µm` (`8.43%` utilization)**.
- **`ASAP7` (`7 nm` FinFET, `M2..M7` @ `36/48/64 nm` pitch $\implies$ `41.75` usable tracks/µm):** At `64×64 = 4,096` PEs (`3.18 mm` compute core side), global butterfly wiring demands **`164.92 tracks/µm` (`395.0%` congestion)**, forcing commercial/academic global-NTT chips to inflate die area by $4\text{--}5\times$ (`197–247 mm²`) just to buy routing perimeter and MDC buffer SRAM. Our `64×64` `p61` systolic array stays at **`2.778 tracks/µm` (`6.65%` utilization)** at `4,096` PEs—identical to its `6.65%` utilization at `256` PEs.

---

## 2. Hardware Postmortems (`qsag-chip` & `fhegg-rtl`) $\to$ `<10 s` Architectural Reflex Criteria

### 2.1 Why Automated Hardware Workflows Stall on Unroutable Netlists

Direct postmortem inspection of `qsag-chip` (`hardware/{asic,fpga,aws_f2,ass2}`, `history/{academic-pdk-cosplay,dregg180-latch-prototype}`) and `zkml-research` (`docs/HARDWARE.md`) exposes a recurring failure loop: when RTL synthesis succeeds (`exit 0`), hardware workflows treat place-and-route (P&R) congestion, negative slack, or DRC explosions as *backend EDA tuning problems*—spending hours sweeping OpenROAD layer adjustments, placement padding, and TritonRoute rip-up iterations when the netlist has already violated Maxwell/Rent wire conservation at the RTL level. Six concrete postmortem specimens anchor our invariants:

1. **Iteration-0 DRC Wedges & Negative-Slack "Signoff" (`Nangate45` & `Sky130`):** An unbuffered flat crossbar / 4-SRAM prototype wedged OpenROAD detailed routing at **`518,519` DRC violations**; even after manual floorplan surgery (`run_openroad.py`), `Nangate45` closed at `WNS = -15.78 ns` (`38.79 MHz` vs. `100 MHz` target) and `Sky130` aborted post-CTS at **`WNS = -140.72 ns` (`6.22 MHz`)**. By contrast, when `QSAG-NI v2` (`hardware/asic/`) restructured memory around `32` real single-port `RM_IHPSG13_1P_2048x64_c2_bm_bist` / `SRAM22` banks with localized 4-way neighborhood return muxes and registered `FOLD` stages, placement closed cleanly at **`92.83–99.70 MHz` TT (`58.55–62.73 MHz` SS, `950.0 kGE`) on `IHP SG13G2`** and **`66.87–67.01 MHz` TT (`940.3 kGE`) on `Sky130 HD`**.
2. **Imaginary Dual-Port SRAM Blackboxes:** Prototyping against invented `16,384 × 64b` (`128 KiB`) dual-port empty LEF/Liberty stubs (`area : 0.0`) hid **`15.73 mm²` (`IHP SG13G2`) to `28.69 mm²` (`Sky130 HD`)** of real macro silicon, port-collision cycles (`12.8k–54.5k` cycles), and pin-access blockages.
3. **Transparent Latch Time-Borrowing & Buffer Explosion (`Dregg-180`):** Instantiating `4,512` `latrnq_1` latches + `188` clock gates with deep unpipelined cones caused CTS/Resizer to insert `41,000` buffers, ballooning core area from `1.04 mm²` pre-layout to **`2.04 mm²`** (blowing past the `1.733 mm²` `SLOT_0P5X0P5` shuttle budget) while `time_borrow = 10.0` masked `-45.65 ns` SS setup failures. Setting `set_max_time_borrow 0.0` and pipelining into `ASS2-0P5` (`3,136` latches, 4-step CSA) achieved `0` Magic/KLayout DRC and `0` LVS errors inside `SLOT_0P5X0P5`.
4. **Unrolled FPGA Karatsuba LUT Overflow (`ECP5-85F`):** Unrolling 14-multiply quintic $\mathbb{F}_{p^5}$ Karatsuba + wide combinational adders synthesized to **`123,895` LUT4s on an `83,640`-LUT `ECP5-85F` (`148.1%` overflow)**. Time-multiplexing five shared DSP multipliers per clock in `ECP5_COMPACT` / `ECP5_FULLRATE` dropped utilization to **`24,532`–`39,450` LUT4s (`29–47%`)** with **`0` overused wires** at **`76.15–76.65 MHz`**.
5. **Flat Gate-Level RTL Forfeiting DSP Inference (`fhegg-rtl` & `SiliconEquiv.lean`):** Emitting single-bit flat combinational gates (`608` LOC) forfeited FPGA `DSP48E2` inference entirely and hit an **$O(n^{2.4})$ evaluator wall** (`~19 s/vector` at `100k` gates), while unfolding 64-bit primes into raw 136-bit `Int` `omega` goals turned Lean compilation into a multi-hour thermal bottleneck. Moving to **word-level `List (BitVec w)` semantics with `bv_decide`** restores both Yosys `$mul` DSP inference and sub-second bit-blasted proofs.
6. **Partial-Miter Submodule Stubs (`group_ext5`):** Replacing `qsag_mul64_dsp` and `qsag_gl64_reduce` with dummy division stubs (`x / (x | 1)`) during pipelined stage-cut checks risks interface/range mismatches (such as Zama HPU's `mod_reduct_solinas2` elaboration guard silently accepting invalid `INT_POW` gaps, or `NTT_OP_W = 66` vs. `64` bit-width mismatches) unless every stub boundary carries an exact range-and-congruence contract verified end-to-end.

### 2.2 Quantitative `<10 s` Pre-P&R Architectural Invariants (`INV-1`–`INV-6`)

Every candidate tile must pass a `<10 s` Yosys JSON + Liberty/LEF static audit **before** invoking placement or routing (`evaluate_pre_pnr_reflex()` in [`spikes/systolic_tile_wire_model.py`](../spikes/systolic_tile_wire_model.py)):

| Invariant ID | Metric Extracted in `<10 s` (`yosys -p "synth ...; stat -json; write_json"`) | Hard Rejection Threshold | Automated Algebraic / Microarchitectural Diagnosis |
| :--- | :--- | :--- | :--- |
| **`INV-1`** (`WIRE_BISECTION`) | $\eta_{\text{wire}} = \dfrac{B_{\text{cut}} / L_{\text{tile}}}{S_{\text{usable}}}$ across module partition cut ($L_{\text{tile}} = \sqrt{A_{\text{cell}} / u_{\text{target}}}$) | Reject if **$\eta_{\text{wire}} > 0.70$** (`>70%` of usable M2–M5 / M2–M7 tracks pre-CTS) | **Global permutation bottleneck:** Replace spatial radix-$N$ butterfly or Beneš crossbar with 2D nearest-neighbor systolic GEMM / 2-step systolic DFT. |
| **`INV-2`** (`RENT_EXPONENT`) | Empirical Rent exponent $p_{\text{eff}} = \dfrac{\ln(2 B_{\text{cut}} / \bar{k})}{\ln G_{\text{cell}}}$ ($\bar{k} = 4.2$ pins/gate) | Reject repeatable tiles if **$p_{\text{eff}} > 0.60$** | **Non-planar broadcast/transpose:** Convert global operand/twiddle bus into pipelined N$\to$S and W$\to$E systolic fronts ($p_{\text{eff}} \le 0.50$). |
| **`INV-3`** (`FANOUT_CAP`) | Maximum pre-CTS net fanout $F_{\max}$ in mapped JSON netlist (excl. tied constants) | Reject if **$F_{\max} > 32$** | **CTS/Resizer buffer-tree explosion:** Insert per-row / per-column systolic pipeline repeater registers; forbid chip-wide control broadcasts. |
| **`INV-4`** (`WORD_DSP_INFER`) | Preserved word-level `$mul` / `DSP48E2` / Booth macro count vs. RTL wide products, plus `0` invented empty SRAM `.lib` blackboxes | Reject if **$N_{\text{inferred}} < N_{\text{RTL}}$** or any `area == 0` SRAM stub | **Gate-blasted datapath / cosplay SRAM:** Author RTL over word-level `BitVec w` (`bv_decide`) and bind exclusively to real foundry SRAM LEF/Liberty macros (`RM_IHPSG13_1P`, `SRAM22`, `URAM288`). |
| **`INV-5`** (`FPGA_SLR_CAP`) | Mapped FPGA LUT fraction $U_{\text{LUT}}$ and per-cut SLL wire fraction $U_{\text{SLL}}$ across `VU47P`/`V80` SLRs | Reject if **$U_{\text{LUT}} > 75\%$** or **$U_{\text{SLL}} > 25\%$** (`>5,760` of `23,040` SLLs) | **CLB/SLR routing cliff:** Fold wide Karatsuba adders into `12`-DSP cascade (`DSP48E2`) and partition systolic array along unidirectional `laguna`-registered N$\to$S column cuts. |
| **`INV-6`** (`ZERO_BORROW_LEC`) | OpenSTA `max_time_borrow` and unverified blackbox count in sequential SMT2/Lean miter | Reject if **`time_borrow > 0.0 ns`** or **`stubs > 0`** without proved `BitVec` contract | **Timing/soundness mirage:** Enforce `set_max_time_borrow 0.0` across all corners (`TT`/`FF`/`SS`) and prove hierarchical `BitVec` composition with zero uninterpreted arithmetic holes. |

---

## 3. Co-Designed Nearest-Neighbor `Riesel-61` ($p_{61}$) Unified Systolic Tile

### 3.1 Algebraic Foundation: Why $p_{61} = 2^{61} - 2^{54} + 1$ Unifies Hardware and Cryptography

We select the 61-bit Riesel/Proth prime:

$$p_{61} = 2^{61} - 2^{54} + 1 = 127 \cdot 2^{54} + 1 = \texttt{0x1fc0\_0000\_0000\_0001} \quad (\log_2 p_{61} \approx 60.9887\text{ bits}).$$

Verified in [`systolic_tile_wire_model.py`](../spikes/systolic_tile_wire_model.py) (`verify_p61_algebra()`), $p_{61}$ simultaneously satisfies five structural properties that neither Goldilocks ($2^{64}-2^{32}+1$) nor generic 32/62-bit NTT primes combine:

1. **Exact Gentry–Lee Multivariate Matrix-Ring Splitting (`2-adicity = 54`, odd prime factor `127`):** Because $p_{61} - 1 = 2^{54} \cdot 127$ (primitive root $g = 3$), $\mathbb{F}_{p_{61}}^\times$ natively contains:
   - the Gaussian imaginary unit $I = 3^{(p_{61}-1)/4} = \texttt{0x1f3c9519fc8bc162}$ ($I^2 \equiv -1 \pmod{p_{61}}$), unlocking Gentry–Lee's isomorphism $\mathbb{Z}_{p_{61}}[i] \cong \mathbb{F}_{p_{61}}^2$ via $(a + bi) \mapsto (a + bI, a - bI)$ (`2025/1935` §5.1) so complex/Gaussian matrix multiplication costs **two** $\mathbb{F}_{p_{61}}$ GEMMs instead of four;
   - primitive $4n$-th roots of unity for every $n = 2^k \le 2^{52}$; and
   - primitive $127$-th root $\eta_{127} = 3^{2^{54}} = \texttt{0x1215bd67366f1ee6}$, so the odd cyclotomic factor $\Phi_{127}(W)$ splits **completely into $\varphi(127) = 126$ linear factors** over $\mathbb{F}_{p_{61}}$. Thus $R'_{p_{61}} = \mathbb{Z}_{p_{61}}[i][X, Y, W]/\langle X^n - i, Y^n - i, \Phi_{127}(W)\rangle$ packs **$2\varphi(127) = 252$ exact integer matrices** in $M_n(\mathbb{Z}_t)$ at **100% slot density** (`1,032,192` slots at $n=64$, $N_{\text{RLWE}} = 16,128$; `4,128,768` slots at $n=128$, $N_{\text{RLWE}} = 32,256$).
2. **68-Bit Lazy Systolic MAC Guard Band (`128` Accumulations per Reduction):** Because $p_{61} < 2^{61}$ inside a standard 64/68-bit datapath, a 68-bit accumulator `acc[67:0]` absorbs **up to $128$ unreduced $\mathbb{F}_{p_{61}}$ terms** without overflow. Folding the 7-bit overflow $g = \text{acc}[67:61] \in [0, 127]$ uses only $2^{61} \equiv 2^{54} - 1 \pmod{p_{61}}$:
   $$\text{acc} \equiv \text{acc}[60:0] + (g \ll 54) - g \pmod{p_{61}}, \quad \text{where } (g \ll 54) \le 127 \cdot 2^{54} = p_{61} - 1.$$
3. **Constant-Time, Zero-Multiplier $122$-Bit Hardware Product Reduction:** Naive application of $2^{61} \equiv 2^{54} - 1$ to a $122$-bit product $x = a \cdot b$ ($0 \le a, b < p_{61}$) would shrink width by only $7$ bits per stage ($122 \to 115 \to \dots$, requiring 9 serial stages). Instead, iterating the congruence yields the exact telescoping identity for $j \in \{0, \dots, 8\}$:
   $$2^{61 + 7j} \equiv 2^{54} - \sum_{m=0}^{j} 2^{7m} \pmod{p_{61}}.$$
   Partitioning $x_{\text{hi}} = \lfloor x / 2^{61} \rfloor$ (61 bits) into nine 7-bit slices $u_0, \dots, u_8$ ($u_8 \le 31$) and computing the nine 11-bit suffix sums $s_m = \sum_{j=m}^{8} u_j \le 1047 < 2^{11}$ swaps the double sum into:
   $$x \equiv x_{\text{lo}} + s_0 \cdot 2^{54} - \sum_{m=0}^{8} s_m \cdot 2^{7m} \pmod{p_{61}}.$$
   **Zero-gate wire-concatenation property:** Because every $s_m$ is strictly $< 2^{11}$ (`11` bits) while even indices $2k$ and odd indices $2k+1$ are spaced by **$14$ bits** ($2^{14k}$ and $2^{14k+7}$), the 9-term sum collapses into **two zero-gate wire concatenations**:
   $$D_{\text{even}} = \big\|_{k=0}^{4} s_{2k} \text{ at } 14k, \qquad D_{\text{odd}} = \big\|_{k=0}^{3} s_{2k+1} \text{ at } 14k+7, \qquad D_{\text{even}} + D_{\text{odd}} = \frac{128\,x_{\text{hi}} - s_0}{127} \le p_{61} - 1.$$
   Reducing $s_0 = 127 q_{127} + r_{127}$ ($q_{127} \in [0, 8], r_{127} \in [0, 126]$ via a single 8-bit adder `ra + qa >= 127`) uses $127 \cdot 2^{54} \equiv -1 \pmod{p_{61}}$ to form:
   $$z_{\text{raw}} = x_{\text{lo}} + (r_{127} \ll 54) - q_{127} - D_{\text{even}} - D_{\text{odd}} \in (-p_{61},\; 2p_{61}).$$
   A single constant-time 3-way multiplexer (`{z_raw + p61, z_raw, z_raw - p61}`) produces the exact canonical residue in $[0, p_{61})$ using **zero DSP multipliers** (~`210` LUT6s / CARRY8s on UltraScale+, and `12` `DSP48E2`s total for the `61×61` unsigned product vs. `16` `DSP48E2`s for 64-bit Goldilocks in `qsag_gl64_mul_f2_dsp`).
4. **99.22% Rejection-Free On-Tile PRG Sampling:** Because $p_{61} / 2^{61} = 1 - 2^{-7} + 2^{-61} = \mathbf{99.21875\%}$ (`127/128`), drawing two 61-bit words per clock from a column-header `ChaCha12` / `AES-256-CTR` stream generator into a 4-entry elastic skid FIFO sustains **1.000 uniform $\mathbb{F}_{p_{61}}$ elements/clock** with underflow probability $< 2^{-128}$.
5. **Extension-Field Soundness Subtlety (`U^4 - 3` vs. `U^5 - U - 5`):** Because $\gcd(5, p_{61}-1) = \gcd(5, 2^{54}\cdot 127) = 1$, every element of $\mathbb{F}_{p_{61}}$ is a fifth power, so Goldilocks-style $U^5 - 3$ is **reducible** over $\mathbb{F}_{p_{61}}$! For 128-bit+ `vFHE` sumcheck and beyond-Johnson PCS (`DKT26` requiring $\log_2 |\mathbb{F}_{\text{ext}}| \ge 192$ bits), our tile uses either the **irreducible quartic binomial $\mathbb{F}_{p_{61}}[U]/(U^4 - 3)$ (`243.96` bits)** or the **irreducible quintic trinomial $\mathbb{F}_{p_{61}}[U]/(U^5 - U - 5)$ (`304.95` bits)**, both Rabin-verified in `systolic_tile_wire_model.py`.

### 3.2 Planar Tile Microarchitecture & Strictly Nearest-Neighbor Dataflow

```mermaid
flowchart LR
  subgraph NorthHdr["North Column Headers (M cols)"]
    PRG["ChaCha12 / AES-CTR PRG\n(a-poly & VOLE mask, 99.22% hit)"]
    SRAM_N["Banked Tile / Limb SRAM\n(Weights, Twiddles, KSK b-half)"]
  end

  subgraph Array["M x M Planar Riesel-61 Systolic Array (138 wires/boundary)"]
    direction TB
    PE00["PE(0,0)\n61x61 Mul (12 DSP / Booth)\nZero-Mul p61 Suffix-CSA\n68b Lazy Guard-Band MAC"]
    PE01["PE(0,1)\nN->S: 62b | W->E: 68b\nCtrl: 8b (sol/eol/mode)"]
    PE10["PE(1,0)\nModes: GEMM | 2-Step DFT\nLimb-BConv | HSS"]
    PE11["PE(1,1)\nZero Global Crossbars\nRent p = 0.44..0.45"]
    PE00 -->|"W->E 68b psum"| PE01
    PE10 -->|"W->E 68b psum"| PE11
    PE00 -->|"N->S 62b op"| PE10
    PE01 -->|"N->S 62b op"| PE11
  end

  subgraph EastFold["East Drain & vFHE Fold (M rows)"]
    FOLD["Producer-Consumer EinSumcheck\n& F_{p61^4} / F_{p61^5} Horner Fold\n(0 Extra HBM Bytes)"]
  end

  PRG -->|"50% KSK a_ij on-tile"| PE00
  SRAM_N -->|"50% KSK b_ij / Pt / Limb"| PE01
  PE01 -->|"Drain C_jk"| FOLD
  PE11 -->|"Drain C_jk"| FOLD
```

Every inter-PE boundary is strictly registered N$\to$S (`62` bits: 61-bit `p61` scalar + valid) and W$\to$E (`68` bits: 61-bit + 7-bit lazy guard-band partial sum + `8` framing/mode bits = **`138` unidirectional wires**). Four execution modes time-share the exact same multiplier and `p61` reducer with zero external permutation hardware:

1. **Mode 1 — Gentry–Lee `M_n(\mathbb{Z}_{p_{61}})` Matrix-FHE (`ct × pt` & `ct × ct`):** Under $R'_{p_{61}}$, `ct × pt` (`(b_u ⊛ v, a_u ⊛ v)`) executes as $2 \times (\ell+1) \times 2\varphi(127)$ dense $n \times n$ systolic GEMMs over $\mathbb{F}_{p_{61}}$ (**zero rotations, zero key-switches**—just $6\times$ raw plaintext GEMM MACs at $\ell+1 = 3$ limbs!). `ct × ct` executes $4$ polynomial traces (`12×` plaintext MACs) followed by two `Switch_big` relinearizations. Inside each $n \times n$ systolic GEMM ($n \in \{64, 128\}$), PEs accumulate up to $128$ inner-product products using the 68-bit lazy guard band or stream cycle-by-cycle at $II = 1$.
2. **Mode 2 — Small-$N'$ 2-Step Systolic DFT + Osiris Limb-Interleaved `BConv` + HAWK `FW-KDS` + On-Tile PRG `a`-Expansion:**
   - **Zero butterfly networks:** Because $R'_{p_{61}}$ factors the 16K/32K ring into short axes $X$ ($n \in \{64, 128\}$), $Y$ ($n \in \{64, 128\}$), and $W$ ($\varphi(127) = 126 = 9 \times 14$ via Rader's prime-127 cyclic convolution), every 1D NTT/iNTT is a **2-step factorized small matrix multiply** ($8 \times 8$ = `17` MACs/scalar for $n=64$; $8 \times 16$ = `25` MACs/scalar for $n=128$; $9 \times 14$ = `24` MACs/scalar for $W$) executed directly on the systolic GEMM array (`100%` PE utilization, saving Osiris's `75.8 mm²` MDC + Beneš area!).
   - **Lockstep limb-interleaved `BConv` & `FW-KDS`:** Following Osiris (`ACM TACO 2026`), residues stream in limb-interleaved round-robin order so `BConv` and HAWK's fixed-word `Half-RConv` (`MICRO 2025`, $d_g = 3$ fixed-word digits) execute immediately as small $(\ell+1) \times (d_g+1)$ systolic matmuls without waiting for full-polynomial iNTT completion.
   - **50.0% on-tile PRG KSK compression:** North-border PRG engines regenerate `evk.a` on the fly from a 256-bit key seed while HBM streams only `evk.b`, cutting `2× Switch_big` off-chip key traffic from `378 MiB` $\to$ **`189 MiB`** ($n=64$) and `1,512 MiB` $\to$ **`756 MiB`** ($n=128$)—completely hidden under systolic compute (**`0.0%` HBM stall**).
3. **Mode 3 — `Matrix-HSS` Custodian Share GEMMs:** Each custodian evaluates additive/authenticated shares $\llbracket A \rrbracket_c \cdot \llbracket B \rrbracket_c \in M_n(\mathbb{F}_{p_{61}})$ in a single limb (`1×` GEMM pass, `32`-bit exact fixed-point payload per slot) while North-border PRGs expand pseudorandom zero-shares / silent-VOLE masks at zero memory-bandwidth cost.
4. **Mode 4 — Producer-Consumer Fused `EinSumcheck` & $\mathbb{F}_{p_{61}^4}$ / $\mathbb{F}_{p_{61}^5}$ Folding:** As ciphertext or HSS output matrices drain out of the East edge of the systolic array, East-border PEs fold adjacent hypercube evaluations $f(0, x') + r_i (f(1, x') - f(0, x'))$ over $\mathbb{F}_{p_{61}}[U]/(U^4 - 3)$ **before** writing to SRAM/HBM. Witness commitment/folding adds only **`+3.12%` ($n=128$) to `+6.25%` ($n=64$) MACs** and **`0` extra HBM bytes**, completely sidestepping Zama HPU's `409.6 GB/s` intermediate tap bottleneck.

---

## 4. Concrete Target Pricing (`IHP SG13G2`, `AWS EC2 F2`, `ASAP7`) & Cloud Economics

Tables 2a and 2b report the exact outputs of [`spikes/systolic_tile_wire_model.py`](../spikes/systolic_tile_wire_model.py) across all three hardware targets for $\ell + 1 = 3$ `p61` limbs ($\log_2 q \approx 183$ bits, $\log_2(q q_o) \approx 244$ bits, $>128$-bit RLWE security at $N_{\text{RLWE}} \in \{16,128;\, 32,256\}$), pricing `16`-bit exact plaintext payloads per slot in Matrix-FHE (`16.52 Mbit` at $n=64$; `66.06 Mbit` at $n=128$) and `32`-bit exact fixed-point shares in Matrix-HSS (`33.03 Mbit` at $n=64$; `132.12 Mbit` at $n=128$).

### Table 2a: Concrete Physical Implementation & Resource Summary

| Target Platform | Role | Systolic Grid (`PEs`) | Closed Clock | Sustained `p61` GMAC/s | Wire / SLL Congestion | Area / FPGA Resource Breakdown | On-Chip SRAM | Off-Chip BW (`PRG KSK eq.`) | Total Power |
| :--- | :--- | :---: | :---: | :---: | :---: | :--- | :---: | :---: | :---: |
| **`IHP SG13G2`** (`130 nm` SiGe BiCMOS) | Open-PDK MPW Tapeout | `8 × 8` (`64`) | **`125 MHz`** TT (`85 MHz` SS) | `7.20` | **`8.43%`** (`0.246 / 2.92` trk/µm) | **`33.27 mm²`** (`22.03 mm²` logic + `7.68 mm²` = `16× RM_IHPSG13_1P_2048x64` + `12%` padring) | `0.25 MiB` (`256 KiB`) | `6.4 GB/s` DDR-LVDS (`12.8 GB/s` eq.) | **`0.66 W`** |
| **`AWS EC2 F2`** (`VU47P`, `16 nm` 3-SLR) | Rentable Cloud FPGA (`~$0.66/hr` spot) | `16 × 36` (`576` = `3× 16×12`) | **`300 MHz`** (HDK signoff) | `155.52` | **`14.60%`** SLL (`3,360 / 23,040` per SLR cut) | **`76.6%` DSP48E2** (`6,912/9,024`, `12`/PE), **`49.7%` LUT** (`648k`), **`80.0%` URAM** (`768`), **`47.6%` BRAM** (`960`) | `31.22 MiB` | `380.0 GB/s` HBM2 (`760.0 GB/s` eq.) | **`91.50 W`** (`<150 W` F2 slot) |
| **`ASAP7`** (`7 nm` Predictive FinFET) | Iso-Node Comparator vs. `3–16 nm` ASICs | `64 × 64` (`4,096` = `4× 32×32`) | **`1.00 GHz`** (`800 MHz` slow) | `3,768.32` (`7.54 TOPS` 61b) | **`6.65%`** (`2.778 / 41.75` trk/µm) | **`44.94 mm²`** (`11.71 mm²` logic + `15.10 mm²` SRAM + `14.80 mm²` HBM3 PHY + `8%` collar) | `32.00 MiB` | `1,024.0 GB/s` HBM3E (`2,048 GB/s` eq.) | **`31.09 W`** |

### Table 2b: End-to-End Latency & Sustained Retired Plaintext Throughput (`Gbps`)

| Target Platform | Regime ($252$ Matrices/ct) | `Matrix-FHE` `ct × pt` Latency | `ct × pt` Plaintext `Gbps` | `Matrix-FHE` `ct × ct` (`+2× Switch_big`) | `ct × ct` Plaintext `Gbps` | KSK HBM Stall % | `Matrix-HSS` Share GEMM Latency | `Matrix-HSS` Plaintext `Gbps` | Fused `EinSumcheck` + $\mathbb{F}_{p_{61}^4}$ Fold Tax |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **`IHP SG13G2`** (`64` PEs @ `125 MHz`) | $n=64$ (`1.03M` slots) | `55.05 ms` | **`0.300 Gbps`** | `501.19 ms` | `0.033 Gbps` | `0.0%` | `9.17 ms` | **`3.600 Gbps`** | `+6.25%` MACs, `0 B` HBM |
| **`IHP SG13G2`** (`64` PEs @ `125 MHz`) | $n=128$ (`4.13M` slots) | `440.40 ms` | `0.150 Gbps` | `2,761.69 ms` | `0.024 Gbps` | `0.0%` | `73.40 ms` | `1.800 Gbps` | `+3.12%` MACs, `0 B` HBM |
| **`AWS EC2 F2`** (`576` PEs @ `300 MHz`) | $n=64$ (`1.03M` slots) | **`2.55 ms`** | **`6.480 Gbps`** | **`23.20 ms`** | **`0.712 Gbps`** | `0.0%` | **`0.425 ms`** | **`77.760 Gbps`** | `+6.25%` MACs, `0 B` HBM |
| **`AWS EC2 F2`** (`576` PEs @ `300 MHz`) | $n=128$ (`4.13M` slots) | `20.39 ms` | `3.240 Gbps` | `127.86 ms` | `0.517 Gbps` | `0.0%` | `3.40 ms` | `38.880 Gbps` | `+3.12%` MACs, `0 B` HBM |
| **`ASAP7 7nm`** (`4,096` PEs @ `1.0 GHz`) | $n=64$ (`1.03M` slots) | **`0.121 ms`** | **`136.533 Gbps`** | **`0.957 ms`** | **`17.253 Gbps`** | `0.0%` | **`0.024 ms`** | **`1,365.333 Gbps`** *(HBM-roof)* | `+6.25%` MACs, `0 B` HBM |
| **`ASAP7 7nm`** (`4,096` PEs @ `1.0 GHz`) | $n=128$ (`4.13M` slots) | **`0.841 ms`** | **`78.514 Gbps`** | **`5.275 ms`** | **`12.523 Gbps`** | `0.0%` | **`0.140 ms`** | **`942.080 Gbps`** *(Compute-roof)* | `+3.12%` MACs, `0 B` HBM |

> [!IMPORTANT]
> **Architectural & Economic Verdict (`ASAP7` vs. HERACLES/Osiris, and `AWS F2` vs. Commodity TPUs):**
> 1. **4.4×–5.5× Smaller Silicon at `6.65%` Routing Utilization:** On `ASAP7` 7 nm, the `4,096`-PE `p61` systolic chip occupies **`44.94 mm²` at `31.1 W`**—**`4.38×` smaller than Intel HERACLES (`197 mm²`)** and **`5.49×` smaller than Osiris (`246.9 mm²`)**—because Gentry–Lee's multivariate trace eliminates BSGS rotation-key caches (`32 MiB` vs. `210–588 MB` SRAM) and 2-step systolic DFTs eliminate global $N=2^{16}$ butterfly/Beneš crossbars.
> 2. **Disciplined Hardware Staging (No Premature Tapeout):** Because Gentry–Lee Matrix-FHE, Matrix-HSS, and `EinSumcheck` are all **dense modular GEMMs**, they are also the exact workloads where commodity AI systolic arrays (`TPU v6e` via `CROSS`/`MORPH` RNS-lazy INT8 MXU GEMMs, `451×` perf/W vs. CPU) shine with **zero custom RTL**. Accordingly, the physically honest execution sequence is:
>    - **Step 1 (Cloud AI Baseline):** Benchmark `Riesel-61` / RNS-lazy Gentry–Lee GEMMs + `EinSumcheck` on GPU TensorCores / TPU MXUs first.
>    - **Step 2 (`AWS EC2 F2` Spot @ `~$0.66/hr`):** Prototype the `16×36` (`576`-PE, `12`-DSP/PE, `14.6%` SLL) systolic RTL in Lean 4 word-level `BitVec` (`bv_decide` $\to$ SystemVerilog), proving producer-consumer `vFHE` tap fusion and `50%` PRG key-bandwidth compression on live HBM2 hardware without buying a `$9,500` Alveo V80.
>    - **Step 3 (`IHP SG13G2` Open-MPW Shuttle):** Tape out a compact `4×4` (`~10.8 mm²`) or `8×8` (`33.3 mm²`) `IHP SG13G2` silicon demonstrator with real `RM_IHPSG13_1P_2048x64` foundry SRAMs (`8.43%` M2–M5 routing congestion, `set_max_time_borrow 0.0`, `0` DRC/LVS) to anchor physical power-per-MAC (`28.5 pJ/MAC` @ `130 nm` $\to$ `1.85 pJ/MAC` @ `7 nm`).

---

## Primary References

- Intel Corp. (Golder, Mathew et al.), *"HERACLES: 8192-Way SIMD Programmable Scalable Fully-Homomorphic Encryption SoC for Privacy-Preserving Cloud Computing in Intel 3 CMOS,"* IEEE ISSCC, Feb 2026 (`doi:10.1109/isscc49663.2026.11409291`).
- C. Gentry and Y. Lee, *"Fully Homomorphic Encryption for Matrix Arithmetic,"* IACR ePrint `2025/1935`, Oct 2025; E. Crockett, C. Gentry, H. Kim, Y. Lee, and Y. Lee, *"Efficient Bootstrapping in Fully Homomorphic Encryption for Matrix Arithmetic,"* IACR ePrint `2026/956`.
- A. Ebel and B. Reagen, *"Osiris: A Systolic Approach to Accelerating Fully Homomorphic Encryption,"* ACM TACO, Vol. 23, No. 1, Mar 2026 (`doi:10.1145/3788287`, `arXiv:2408.09593`).
- *"HAWK: Fully Homomorphic Encryption Accelerator with Fixed-Word Key Decomposition Switching,"* 58th IEEE/ACM MICRO, pp. 1719–1734, Oct 2025 (`doi:10.1145/3725843.3756123`).
- Z. Xu, J. Adivarahan, R. Kannan, and V. K. Prasanna, *"FPGA Acceleration of Fully Homomorphic Encryption with Adaptive Key Switching,"* `arXiv:2609.09423`, Sep 2026.
- D. Ovchinnikov et al. (Cornami, Inc.), *"Resource Estimation of CGGI and CKKS Scheme Workloads on FracTLcore Computing Fabric,"* `arXiv:2510.16025`, Oct 2025.
- Belfort Labs (M. Van Beirendonck, F. Turan et al.), *"Velox: TFHE Accelerator on AMD Alveo V80,"* Mar 2026; Zama, *HPU Open-Source SystemVerilog Architecture (`ntt_core_gf64` / `ntt_acc_modsw`)*.
- J. Tong et al., *"MORPH: Enabling AI ASICs for Zero Knowledge Proof,"* ACM/IEEE DAC 2026 (`arXiv:2604.17808`); *"CROSS,"* IEEE HPCA 2026 (`ePrint 2026/160`).
- J. Mo et al., *"When Proofs Meet Hardware: Comparing NTT and SumCheck in Zero-Knowledge Systems,"* `arXiv:2606.16146`, Jun 2026.
- N. Samardzic et al., *"CraterLake,"* ISCA 2022; J. Kim et al., *"BTS,"* ISCA 2022 (`doi:10.1145/3470496.3527415`); J. Kim et al., *"ARK,"* MICRO 2022; J. Kim et al., *"SHARP,"* ISCA 2023 (`doi:10.1145/3579371.3589053`).
