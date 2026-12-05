# Compiled Kernel Benchmarks, Synthesizable `p61` RTL, and Yosys/Verilator Verification

This report documents the empirical silicon synthesis, cycle-accurate Verilator differential cosimulation, and compiled Rust benchmarks (`x86_64` Intel Core `i9-12900`) backing the routing-first hardware and continual encrypted custody claims in [`notes/routing-first-asic-fpga-architecture.md`](./routing-first-asic-fpga-architecture.md) and [`notes/crosspollinated-dark-matrix-hss-vfhe.md`](./crosspollinated-dark-matrix-hss-vfhe.md).

Tags (as in the README): *measured* = a number in a result file under `validation/results/`, named at the table; *reported* = a local run whose output is not archived; *modeled* = output of a cost model; *external* = a number from outside this repository. Status of the review gates: [`gate-closure-audit.md`](./gate-closure-audit.md).

Where each part stands: Part 1 (RTL) is *measured*: the Verilator, Yosys, fanout and guard-mutant logs are archived in `validation/results/`. Parts 2 and 3 (the `benches/` crate) are *reported*: `bench_hfhss` prints its tables and no output file is archived. Target: `bench_hfhss` writes a JSON result file into `validation/results/`, and the next run of these kernels is compared against the figures below as our own earlier version.

Source artifacts:
- **Synthesizable RTL & Verification (`rtl/`)**:
  - `rtl/p61_wire_reducer.v` — 122-bit multiplier-free constant-time wire-concatenation / suffix-sum reducer modulo $p_{61} = 2^{61} - 2^{54} + 1$.
  - `rtl/p61_systolic_pe.v` — 3-stage pipelined nearest-neighbor Processing Element (`3x4` balanced unsigned partial-product decomposition $\to$ `12` `DSP48E2` slices, `p61_wire_reducer`, 68-bit lazy guard-band accumulator with hardware `ovf == 127` saturation pre-fold).
  - `rtl/p61_systolic_tile_4x4.v` — `4x4` planar N$\to$S / W$\to$E nearest-neighbor systolic tile (`16` PEs, `192` `DSP48E2`s, 3-cycle-per-column W$\to$E systolic skew contract).
  - `rtl/tb_p61_pe.cpp` & `rtl/tb_p61_tile.cpp` — C++17 Verilator differential cosimulation testbenches for the reducer, single PE, and full `4x4` systolic tile against `__uint128_t` reference arithmetic.
  - `rtl/synth_check.ys` — Automated Yosys synthesis & pre-P&R architectural invariant gate.
- **Compiled Rust 2021 Benchmark Crate (`benches/`)**:
  - `benches/Cargo.toml`, `benches/src/lib.rs`, `benches/src/bin/bench_hfhss.rs` (`rustc 1.99`, `opt-level = 3`, `lto = "thin"`, `codegen-units = 1`, zero `clippy` warnings, deterministic pre-benchmark algebraic and protocol self-tests).

---

## 1. Part 1: Synthesized `p61` RTL, Verilator Differential Cosim, and Pre-P&R Wire Audit

### 1.1 Verilator `-Wall` Lint & Differential Cosimulation (`rtl/tb_p61_pe.cpp`)

Compiled under `Verilator 5.054` with `-Wall` (**0 warnings** across `p61_wire_reducer.v`, `p61_systolic_pe.v`, and `p61_systolic_tile_4x4.v`) and executed against `__uint128_t` `(x % P61)`. *Measured*: `validation/results/tb_p61_pe.log` (`aarch64`, lint and build commands, the result line); the `x86_64` (`i9-12900`) run is *reported*.

| Verification Target | Test Vector Coverage | Reference Oracle | Mismatches |
| :--- | :--- | :--- | :---: |
| `p61_wire_reducer` (full `[0, 2^122 - 1]`) | **110,661** vectors: `0`, `1`, `p61-1`, `p61`, `2*p61`, $\pm 2048$ neighborhoods around `(p61-1)^2`, `2^122 - 1`, max-subtraction `x_lo = 0` stress, all $2^k \pm 1$ ($k \in [0,122)$), all base-127 suffix boundaries $s_0 \in [0, 1047]$, + **100,000** random 122-bit & $a \cdot b$ vectors | `(uint64_t)(x % P61)` | **0** |
| `p61_systolic_pe` (stationary lazy MAC + `ovf == 127` guard) | **65** bursts (**4,860** MACs) across lengths `1..128` **plus `K = 512` at max norm `(p61 - 1)^2`**, verifying hardware `ovf == 127` saturation pre-fold without modulo-$2^{68}$ wraparound | `sum((a_t * b) % P61) % P61` | **0** |
| `p61_systolic_pe` (W$\to$E systolic chain) | **1,000** streaming 68-bit incoming lazy partial sums including saturated `ovf == 127` (`(127 << 61) | (2^61 - 1)`) chained West$\to$East | `(w_psum + (a * b) % P61) % P61` | **0** |
| `p61_systolic_tile_4x4` (`rtl/tb_p61_tile.cpp`) | **2,048** W$\to$E systolic chain outputs (`512` beats $\times 4$ rows, incl. `ovf == 127` west saturation) + **2,048** N$\to$S border checks + `4 x 512` stationary max-norm MACs + `acc_clear` | `(west + sum_c a_c * w_c) % P61` | **0** |

### 1.2 Yosys `0.70` Generic & Xilinx Virtex UltraScale+ (`xcup` / AWS F2 `VU47P`) Synthesis

*Measured*: `validation/results/rtl_synth_check.log`, the full output of `yosys -s rtl/synth_check.ys` (`synth` generic gate mapping + `synth_xilinx -family xcup` mapping to Virtex UltraScale+ primitives; exit status 0, every `select -assert-*` in the script passed). The 640-PE row is *modeled* from the tile row:

| Module *(synthesized)* | Word `$mul` in Reducer | `xcup` `DSP48E2` Count | `xcup` `FDRE` Flip-Flops | `xcup` `CARRY4` Chains | `xcup` LUT2..LUT6 (+ INV) | `xcup` Est. Logic Cells (LCs) | Generic Gate / Cell Count (`synth`) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `p61_wire_reducer` (`122b -> 61b`) | **0** *(asserted)* | **0** *(asserted)* | **0** | 96 | 333 (+ 61 INV) | **219** | **1,526** gates |
| `p61_systolic_pe` (`1` PE, incl. reducer & `ovf == 127` fold) | **0** | **12** *(asserted)* | **882** | 224 | 1,270 (+ 170 INV) | **955** | 28,332 cells (if DSP-less) |
| `p61_systolic_tile_4x4` (`16` PEs) | **0** | **192** *(asserted)* | **14,112** | 3,584 | 20,192 (+ 2,720 INV) | **15,008** | Hierarchical `16 x PE` |
| **Modeled `640`-PE Array (`40` `4x4` tiles on 1 `VU47P`)** | **0** | **7,680 (`85.1%` of `9,024`)** | **564,480 (`21.6%` of `2.61M`)** | 143,360 | 807,680 (`62.0%` raw LUTs) | **600,320 (`46.0%` of `1.30M`)** | Fits 1 `VU47P` w/ `>54%` LC slack *(modeled)* |

### 1.3 Pre-P&R Architectural Wire & Routing Invariant Audit (`p61_systolic_tile_4x4`)

Extracted from the Yosys netlist of `p61_systolic_tile_4x4`. *Measured*: `validation/results/rtl_synth_check.log` (DSP, latch and multiplier assertions, port bits), `validation/results/rtl_tile_fanout.log` (net-bit fanout of the un-flattened tile, with the script that computes it), `validation/results/rtl_guard_mutants.log` (`rtl/check_guard_mutants.sh`):

| Pre-P&R Invariant | Rejection Threshold | Synthesized `p61_systolic_tile_4x4` Value | Status |
| :--- | :--- | :--- | :---: |
| Reducer word/DSP multipliers (`t:$mul`, `t:DSP48E2`) | `== 0` | **`0` `$mul`, `0` `DSP48E2`** (`d_even` and `d_odd` are wire concatenations; suffix sums + 65b fold use `219` LCs) | **PASS** |
| PE DSP inference (`t:DSP48E2` per PE) | `== 12` (`21/20/20 x 16/15/15/15`) | **`12` `DSP48E2`s / PE**, **`192` `DSP48E2`s / `4x4` tile** (`0` overflow into LUT multipliers) | **PASS** |
| Hardware 68-bit MAC guard enforcement | Saturation fold (`ovf == 127`) | **Hardware `ovf == 127` pre-fold** (redundant `mac_guard_cnt_q`/`cnt_fold` removed), cosim clean at `K = 512` max norm on both PE and `4x4` tile. Mutant check (`rtl/check_guard_mutants.sh`): disabling `guard_sat` (`nosat`) fails both PE and `4x4` tile cosimulations | **PASS** |
| Inter-PE data-net fanout (`max_fanout`) | `<= 16` | **`1`** across all `2,328` inter-PE mesh bits (strictly point-to-point N$\to$S and W$\to$E); the only fanout-16 bits are `clk` and `rst_n` | **PASS** |
| Tile boundary I/O perimeter | $O(M)$ perimeter | **`1,798` bits** (`778` in + `1,020` out; tile perimeter scales linearly with side $M$) | **PASS** |
| Level-sensitive latches (`$_DLATCH_*`, `LDCE`) | `== 0` (`set_max_time_borrow 0.0`) | **`0` latches** (`882` edge-triggered `FDRE` registers per PE) | **PASS** |

---

## 2. Part 2: Compiled Rust Kernel Benchmarks (`benches/` on `x86_64` `i9-12900`, *reported*)

All benchmarks run deterministic bit-exactness and tamper-rejection assertions (`[Self-Test 1/3] PASS`, `[Self-Test 2/3] PASS`, `[Self-Test 3/3] PASS`) prior to timing on Linux `x86_64` (`Intel Core i9-12900`, AVX2 `vpmovzxbw` + `vpmaddwd`, `16 GiB` cgroup, `22` hardware threads).

### 2.1 Kernel Bench 1 — 61-Bit Field (`p61`) & Quintic `B61Ext5` (`GF(p61)[X]/(X^5 - X - 5)`)

| Arithmetic Kernel *(reported)* | Uncontended `1T` (`ns/op`) | Shared-Host Run (`ns/op`) | Speedup vs Mont64 Baseline |
| :--- | :---: | :---: | :---: |
| Standard 64-bit Montgomery Mul (`Mont64`, 3-mul REDC) | `1.106 ns` (`0.904 Gops/s`) | `2.425 ns` (`0.412 Gops/s`) | `1.00x` |
| Eager `p61` Multiplier-Free Mul (`mul_p61`) | `2.271 ns` (`0.440 Gops/s`) | `3.977 ns` (`0.251 Gops/s`) | `0.49x – 0.61x` *(scalar `cmov` chain)* |
| **`p61` Lazy-128 Guard-Band Dot Product (`1` red / `128` MACs)** | **`0.493 ns/MAC` (`2.030 GMAC/s`)** | **`0.787 ns/MAC` (`1.271 GMAC/s`)** | **`2.25x – 3.08x` faster** |
| Montgomery Quintic Extension (`Mont64Ext5`, `X^5 - X - 5`) | `43.513 ns` (`0.023 Gops/s`) | `70.265 ns` (`0.014 Gops/s`) | `1.00x` |
| **`B61Ext5` (15-mul Karatsuba + 0-mul `X^5 = X + 5` fold)** | **`16.723 ns` (`0.060 Gops/s`)** | **`26.779 ns` (`0.037 Gops/s`)** | **`2.60x – 2.62x` faster** |

### 2.2 Kernel Bench 2 — Matrix-FHE Kernels on One Host (`256x256` Modular GEMM against an `N = 8192` NTT)

Evaluated on a single `256x256` matrix (`16,777,216` modular MACs) and across a **36-matrix Gentry–Lee `C_{127}^{(7)}` Gaussian-period subring trace block** (`2,359,296` entries = `37.75 Mbit` at 16-bit plaintext precision; `603,979,776` modular MACs), using the 17-modulus coprime-byte list `OZAKI_M17 = [256, 255, 253, 251, 247, 241, 239, 233, 229, 227, 223, 211, 199, 197, 193, 191, 181]` (`benches/src/lib.rs`; the self-test checks it equals the list certified by `ozaki_crt8_and_crt17_injective` in `lean/Hfhss/CarryRoundingAndFolding.lean`). All rows are our own kernels on the same host; the NTT row is the alternative the GEMM rows are compared against. The device version of this comparison (the C127 tensor GEMM, int8 against native words, *measured*) is in [`gpu-fhe-rx6750xt.md`](./gpu-fhe-rx6750xt.md):

| Kernel (`36 x 256x256` `C_{127}^{(7)}` Block, *reported*) | `1`-Mat `1T` | `36`-Mat `1T` | `36`-Mat `22T` | `GMAC/s` (`22T`) | Plaintext `Gbps` | Speedup vs `N=8192` NTT (`22T`) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| **Ozaki-II 8-Byte Coprime CRT (`q28 = 268,435,399`)** | **`9.670 ms`** | `348.10 ms` | **`54.44 ms`** | **`11.09 GMAC/s`** | **`0.693 Gbps`** | **`73.3x`** |
| **Lazy-128 Multiplier-Free `u128` GEMM (`p61`)** | **`11.163 ms`** | `401.88 ms` | **`85.17 ms`** | **`7.09 GMAC/s`** | **`0.443 Gbps`** | **`46.9x`** |
| **Ozaki-II 17-Byte Coprime CRT (`p61`, `OZAKI_M17`)** | `26.005 ms` | `936.17 ms` | **`130.87 ms`** | **`4.62 GMAC/s`** | **`0.288 Gbps`** | **`30.5x`** |
| Naive Schoolbook `u128 % p61` GEMM | `96.168 ms` | `3,462.05 ms` | — | `0.17 GMAC/s` (1T) | — | — |
| **`N = 8192` Radix-2 NTT + BSGS Automorphism KS** (`256` aut-KS/mat) | `651.29 ms` | `23,446.61 ms` | **`3,990.77 ms`** | **`0.15 GMAC/s`** | **`0.009 Gbps`** | `1.0x` |

---

## 3. System Bench 3 — Semi-Honest 3-Custodian `Qwen3.5-0.8B` (`16 x 128 x 128`) `Dark-GDN` Step (*reported*)

Implements and verifies bit-exact semi-honest 3-custodian execution over **`q = 2^{27} * p_{61}`** (`~88` bits) with **strict separation between client encryption keys and per-custodian shares** (zero cleartext reconstruction inside protocol execution, fresh non-reused correlations across all `16` heads):
1. **Odd-Conductor `C_{127}^{(7)}` Subring `TM-HSS` (`deg_W = 18`, `n_Y = 256`, `N_sec = 4,608`, `gcd(512, 127) = 1`)**: Benchmarks both the **Slot-CRT `L_0` kernel** and the **Period-Basis `c18` Coset W-Convolution + `tr_c127_pair` Galois-Trace kernel** (`0` NTTs), alongside **apples-to-apples 1D Reversed-Column `M1`** (`N = 32,768` 3-prime NTT), executing **both** encrypted `⊛` contractions (`p_t = S_{t-1}^T k_t` and `y_t = S_t^T q_t`).
2. **Zero-Oracle Rounding, Riesel-Slice Share Lift & Beaver Dual-Share Update**: Executes `4,096` `Damgård et al. 2026/1058` `Po2 -> F_{p61}` carry roundings, `2,048` zero-oracle 3-party Riesel-61 7-bit top-slice share lifts (`[u_t]_{p61} -> [u_t]_q`), and zero-leakage rank-1 Beaver outer-product updates of `⟨s(Y, η) · S_t^T⟩_q` (`128 x 4,608` per head in `TM-HSS`; `32,768`-ring Beaver in `M1`).
3. **`T = 64` Epoch Reverse-Time Adjoint (`p_t` + `y_t`) + Bound 17-Round `B61Ext5` Sumcheck**: Verifies both `p_t` and `y_t` (rejecting adaptive mid-epoch `p_t` lies `Falsifier P1`) and binds `final_f, final_g` to multilinear evaluations, reporting both the custodian/verifier kernels as run and the modeled outer `WhirPcs61 + D1b LogUp` public-ZK layer:

The comparison inside this table is between our own two constructions on the same host: `TM-HSS` over `C_{127}^{(7)}` against the reversed-column `M1` readout. An earlier single-server RLWE prototype, `dark_gdn_continual` (`66,504.11 ms/step` on an Apple M2 Max, *external*: not in this repository, not re-run), is a different machine and is not used as a baseline here.

| Pipeline Stage (`Qwen3.5-0.8B`, `16 x 128 x 128`, `q = 2^27 * p61`) | Tag | `i9-12900` `1T` | `i9-12900` `16T` |
| :--- | :---: | :---: | :---: |
| Pure Local `TM-HSS` Contraction (`p_t + y_t`, 1 custodian, Slot-CRT `L_0`) | *reported* | — | **`14.871 ms/step`** |
| Pure Local `TM-HSS` Contraction (`p_t + y_t`, 1 custodian, **Period `c18 + tr_c127_pair`**) | *reported* | — | **`10.429 ms/step`** *(W-conv `14.776 ms`)* |
| 3-Party `dkop27` Rounding (`4,096` coords) + Riesel-Slice Lift (`2,048` coords) | *reported* | **`0.034 ms` + `0.006 ms`** | — |
| **Full 3-Custodian `C_{127}^{(7)}` `TM-HSS` Step (`p_t` + Lift + Beaver `128x4608` + `y_t`)** | *reported* | **`939.864 ms/step`** | **`258.359 ms/step`** *(3-proc IPC: **`95.08 ms`**)* |
| Full Apples-to-Apples 3-Custodian `M1` (`N = 32,768` 3-Prime NTT + Lift + Beaver) | *reported* | `7,408.751 ms/step` | `1,203.457 ms/step` *(`4.7x` slower)* |
| `T = 64` Epoch `B61Ext5` Sumcheck Prover (`131,072` constraints, total / amortized) | *reported* | `23.788 ms` / **`0.3717 ms`** | `23.788 ms` / **`0.3717 ms`** |
| `T = 64` Reverse-Time Adjoint (`p_t + y_t`) + Bound Sumcheck Verifier (total / amortized) | *reported* | `47.047 ms` / `0.7351 ms` | `6.454 ms` / **`0.1008 ms`** |
| **End-to-End In-Process `TM-HSS` + Adjoint + Sumcheck** | *reported* | **`940.970 ms/step`** | **`258.832 ms/step`** |
| **End-to-End `TM-HSS` + Full `Symphony` Ajtai + `WhirPcs61` + `D1b` LogUp (`T = 64` / `256`)** | *reported + modeled PCS* | — | **`276.937 ms` / `263.812 ms`** |

*(Note, reported: in the dedicated 3-OS-process `validation/` cluster where each worker runs in its own address space and thread pool, 3-custodian `C_{127}^{(7)}` `Dark-GDN` achieves **`95.084 ms/step` p50** (`pubk`, 16T) and **`119.080 ms/step` p50** (`shk` dual-shared `(k_sh, u_sh)`, 22T); see [`notes/scaling-and-custody-validation.md`](./scaling-and-custody-validation.md). Target: archive that run's result file under `validation/results/` so these figures become measured.)*
