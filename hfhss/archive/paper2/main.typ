#set page(paper: "us-letter", margin: (x: 0.68in, y: 0.72in), columns: 2, numbering: "1")
#set text(font: "New Computer Modern", size: 9.5pt)
#set par(justify: true, leading: 0.45em)
#set heading(numbering: "1.1")
#set math.equation(numbering: none)
#show heading: set text(hyphenate: false)
#show heading: set par(justify: false)
#show math.equation: set text(size: 8.6pt)
#set figure(gap: 6pt)
#show heading: set block(above: 0.98em, below: 0.46em)
#show raw: it => {
  let s = it.text.replace("_", "_\u{200b}")
  let s2 = if it.text.len() > 20 {
    s.replace(regex("([a-z0-9])([A-Z])"), m => m.captures.at(0) + "\u{200b}" + m.captures.at(1))
  } else {
    s
  }
  let s3 = s2.replace(regex("([a-f0-9]{16})"), m => m.captures.at(0) + "\u{200b}")
  text(font: ("DejaVu Sans Mono", "Menlo"), size: 7.3pt, hyphenate: false, s3)
}

#let tbl(cols, ..cells) = {
  set par(justify: false)
  text(size: 7.5pt, table(
    columns: cols,
    inset: (x: 3.2pt, y: 3.4pt),
    stroke: none,
    table.hline(stroke: 0.6pt),
    ..cells.pos(),
    table.hline(stroke: 0.6pt),
  ))
}
#let panel(body) = rect(width: 100%, inset: 6.5pt, stroke: 0.5pt + luma(110), radius: 2pt, body)

#let stmt(kind, name, body, src: none, accent: luma(70), bg: luma(246)) = block(
  width: 100%, inset: (x: 6.5pt, y: 5.2pt), above: 0.82em, below: 0.82em,
  stroke: (left: 1.5pt + accent), fill: bg, breakable: true,
)[
  *#kind#if name != none [ (#name)].* #body
  #if src != none {
    v(-0.22em)
    align(right, text(size: 6.9pt, fill: luma(55))[#src])
  }
]
#let theorem(name, body, src: none) = stmt("Theorem", name, body, src: src)
#let lemma(name, body, src: none) = stmt("Lemma", name, body, src: src)
#let definition(name, body, src: none) = stmt("Definition", name, body, src: src)
#let invariant_box(name, body, src: none) = stmt("Invariant", name, body, src: src, accent: rgb("#0f766e"), bg: rgb("#f2fbf9"))
#let falsifier(name, body, src: none) = stmt("Falsifier", name, body, src: src, accent: rgb("#991b1b"), bg: rgb("#fdf4f4"))

#let Tr = math.op("Tr")
#let ord = math.op("ord")
#let Gal = math.op("Gal")
#let cond = math.op("cond")
#let cstar = math.class("binary", "⊛")
#let nround(x) = $lr(⌊ #x ⌉)$
#let bconcat = math.bar.v.double

#place(top + center, float: true, scope: "parent", clearance: 13pt)[
  #align(center)[
    #set par(justify: false)
    #set text(hyphenate: false)
    #text(size: 15.6pt, weight: "bold")[Gaussian-Period Ozaki-II Matrix-FHE and Multiplier-Free Riesel-61 Systolic Silicon]
    #v(6pt)
    #text(size: 10.8pt)[Ember Arlynx]
    #v(2pt)
    #text(size: 8.4pt, fill: luma(60))[`ember@lunar.town`]
  ]
  #v(8pt)
  #block(inset: (x: 14pt))[
    #set par(justify: true, leading: 0.45em)
    #block(fill: luma(232), inset: 6pt)[*Superseded draft. This manuscript predates the implemented bivariate C127 encryption and private adapter evaluator.*]
    *Abstract.* Hardware accelerators for Fully Homomorphic Encryption (`FHE`) inherit a costly mismatch from univariate vector-slot RLWE over $ZZ_Q [X] slash (X^N + 1)$ ($N in {2^15, 2^16}$): custom ASICs dedicate most of their die to `73–512 MB` evaluation-key (`KSK`) memories and chip-spanning NTT/Beneš crossbars whose bisection wire demand grows linearly with array side $M$, while commodity `INT8` AI systolic engines (`TPU v6e` `MXU`, GPU TensorCores) stall on cross-lane Galois shuffles and `64`-pass byte-limb modular reductions. We resolve both bottlenecks through an algebraic-architectural co-design anchored on the 61-bit Riesel prime $p_61 = 2^61 - 2^54 + 1 = 127 dot 2^54 + 1$. First, restricting the auxiliary variable of Gentry–Lee Matrix-FHE from $Phi_127 (W)$ to its index-7 _Gaussian-period cyclotomic subring_ $C_127^((7)) = ZZ[zeta_127]^(H_7)$ ($deg_W = 18$, odd conductor $127$) shrinks RLWE dimension $7.00 times$ (`64,512 -> 9,216`, packing `36` exact $256 times 256$ matrices per ciphertext), keeps normal-basis noise expansion at `239` (vs. $6.47 times 10^15$ in the non-maximal power suborder $ZZ[eta_0]$), and replaces prime-127 Rader FFTs with a closed-form $18 times 18$ shift-circulant `BAT` GEMM. Second, _Ozaki Scheme II_ coprime-byte CRT decomposition (`OZAKI_M8`, `OZAKI_M17` ending at `181`, and `OZAKI_M18`) maps 28-bit and 61-bit modular $256 times 256$ GEMMs onto signed `int8` systolic tiles in `8` and `17` calls (`2.00×` and `3.76×` fewer than byte-limb schoolbook) with deterministic 16-bit quotient extraction and block-hoisted `int32` accumulation bounded by $H_"max" = 511$ (exact integer check in `ozaki_subring_matrix_boot_spike.py`; not mechanized; `OZAKI_M18` is not implemented in Rust). Third, we design a synthesizable _multiplier-free 122-bit wire-concatenation reducer_ (`0` DSPs asserted, `219` Est. LCs) and a 3-stage, 68-bit lazy-guard-band systolic Processing Element (`12` `DSP48E2`s asserted, `889` `FDRE`s, `1,000` Est. LCs/PE, with a live 7-bit `mac_guard_cnt_q` counter and `ovf == 127` saturation pre-fold) in Verilog RTL, checked against `__uint128_t` reference arithmetic on `110,661` reducer vectors, `4,860` lazy MACs including `K = 512` max-norm bursts, and `1,000` chain beats (`0` mismatches; counts from Yosys `0.70` / Verilator `5.054` runs of `rtl/synth_check.ys` and `rtl/tb_p61_pe.cpp`, logs in `validation/results/rtl_synth_check.log` and `validation/results/tb_p61_pe.log`), with Lean 4 proofs about hand-transcribed models of the reducer and fold logic (`Riesel61.lean`, `DeepSoundness.lean`) and of the Ozaki bases (`CarryRoundingAndFolding.lean`). On an Intel Core `i9-12900` (`22` of `24` hardware threads, `16 GiB` cgroup), compiled AVX2 plaintext-domain modular GEMM kernels for a 36-matrix $C_127^((7))$ block run in `54.44 ms` (`q28`), `85.17 ms` (`Lazy-128 p61`) and `130.87 ms` (`Ozaki-M17 p61`) `[Reported]`; an in-repo `N = 8192` single-prime NTT automorphism key-switch proxy (`256` key-switches per matrix, extrapolated ×36) costs `3,990.77 ms`, a `30.5×–73.3×` kernel-level ratio that excludes `Switch_big`, trace and $W$-transform costs on our side. No encryption under the $C_127^((7))$ scheme is implemented. `[Modeled]` analytical rooflines project `13.93 ms` per encrypted $4096 times 4096$ matmul on one `TPU v6e` chip and `6.65%` bisection routing utilization on `7 nm` `ASAP7`.
  ]
]

= Introduction

First-generation homomorphic encryption hardware—spanning fabricated CMOS (`Intel HERACLES` in Intel 3 [GMM+26], `Cornami Mx2` [Ovc+25]), HBM FPGAs (`Belfort Velox`, `Zama HPU`, `Adaptive KLSS` [XAKP26]), simulated academic ASICs (`CraterLake` [SFA+22], `BTS` [KKK+22], `SHARP` [KCK+23], `HAWK` [HAWK25], `Osiris` [ER26]), and GPU/TPU compilers (`CROSS` [TLZ+26], `NPUFHE` [Ke+26])—targets univariate RLWE over $R_Q = ZZ_Q [X] slash (X^N + 1)$ ($N in {2^13, dots, 2^16}$). Evaluating encrypted matrix multiplication on 1D vector slots imposes three severe physical penalties:

1. *Super-perimeter crossbar wiring ($p approx 0.72..0.85$).* A width-$M^2$ spatial NTT or Galois permutation network routes $B_"global" = 128 M^2$ 64-bit wires across the mid-chip bisection while tile perimeter grows only as $M dot L_"PE"$. Moving from `130 nm` to `7 nm` shrinks gate side length $11.15 times$ while metal pitch shrinks $11.7 times$: bisection wire density $rho_"global" (M) = 128 M slash L_"PE"$ diverges linearly in $M$, reaching `[Modeled]` *`395%` of `ASAP7` `7 nm`'s usable M2–M7 routing tracks* at $64 times 64 = "4,096"$ PEs (published 1D-slot designs occupy `197–247 mm²`).
2. *The `73–588 MB` evaluation-key memory wall.* Multiplying $256 times 256$ matrices via `JKLS18` [JKLS18] requires `1,536` Galois slot rotations and `0.88–25 GB` of rotation evaluation keys (`KSKs`). While academic simulations postulated `198–512 MB` of on-die SRAM, reticle yield capped Intel's fabricated `197 mm²` `HERACLES` die at *`73 MB`* (`64 MB` scratchpad + `9 MB` RF) [GMM+26], leaving deep rotation schedules HBM-bandwidth bound.
3. *The `256 : 1` `MXU : VPU` asymmetry on AI silicon.* On a Google `TPU v6e` (`Trillium`), the `256 × 256` `INT8` Matrix Multiply Unit (`MXU`) delivers `1,836 TOPS`, whereas the 32-bit Vector Processing Unit (`VPU`) delivers `7.17 TOPS` (`256×` slower) [TLZ+26, AE26]. Runtime Galois automorphisms $X |-> X^(5^d)$ scatter sub-tile indices across the `XLU` (`1 elem/cycle` scalar penalty on `(8, 128)` `4 KiB` `VReg` tiles), while multiplying two 61-bit matrices via 8-byte schoolbook requires $8^2 = 64$ `MXU` GEMMs plus `11–12` sequential `VPU` shift-subtract passes (`[Modeled]` `449 µs` `VPU` vs. `95 µs` `MXU`). @paradigmtbl contrasts the four known encrypted $256 times 256$ matrix multiplication paradigms on `TPU v6e`.

#figure(
  tbl(
    (1.55fr, 0.52fr, 0.58fr, 0.78fr, 0.95fr, 1.35fr),
    [*Encrypted $256^2$ Paradigm ($L=5$)*], [*Mats/Op*], [*Auts*], [*KSK Size*], [*`TPU v6e` / $256^2$*], [*Primary Hardware Bottleneck*], table.hline(),
    [1D Slot RLWE (`JKLS18 + CROSS`)], [`1`], [`1,536`], [`0.88 GB`], [`~233,100 µs`], [`XLU` gather + `VPU` `KeyInnerProd`],
    [Module-LWE Ring (`Mali 2025/972`)], [`32`], [`0`], [`90.20 GB`], [`~1,720 µs`], [$O(d^3..d^4)$ superoperator KSK OOM],
    [Block-Strassen `SDNB` [IKOS26]], [`1`], [`320`], [`0.14 GB`], [`~39,800 µs`], [`343` `Mult`s + `320` `XLU` trace auts],
    [*Gentry–Lee + `Ozaki-II` + `BAT`-3D*], [*`36`*], [*`0`*], [*`0.227 GB`* (PRG-`a` + Compact-Shoup; `0.453 GB` raw)], [*`3.4–10.3 µs`*], [*Balanced `MXU`/`VPU` (`0` `XLU` auts!)*],
  ),
  placement: top,
  caption: [`[Modeled]` paradigm shootout for encrypted $256 times 256$ matrix multiplication (`TPU v6e` `175 W`; parameter sets targeting $lambda approx 128$; no lattice-estimator run is included in this artifact, so security levels are not estimated).],
) <paradigmtbl>

#figure(
  kind: image, supplement: [Figure],
  placement: top, scope: "parent",
  {
    set text(size: 7.5pt)
    set par(justify: false, leading: 0.36em)
    grid(
      columns: (1.1fr, 1.35fr, 1.35fr),
      gutter: 5pt,
      panel([
        *Conventional 1D Slot RLWE*\
        $ZZ_Q [X] slash (X^65536 + 1)$ (`JKLS18`):\
        - `1,536` Galois rotations / $256^2$;\
        - Global butterfly crossbar\
          ($rho_"wire" prop M -> 395%$ on `7 nm`);\
        - `200–512 MB` simulated SRAM\
          (`73 MB` cap on `197 mm²` silicon).
      ]),
      panel([
        *Path I: Commodity `INT8` AI Silicon*\
        $C_127^((7))$ Subring Matrix-FHE (`deg=18`):\
        - $N_"RLWE" = "9,216"$ (`36` $256^2$ mats/ct);\
        - `18×18` shift-circulant `BAT` (`0` Rader);\
        - *`Ozaki-II` Coprime-Byte CRT:*\
          `8` (`28b`) or `17` (`p61`) `int8` GEMMs,\
          `16b` exact $k$, hoisted $H <= 511$.
      ]),
      panel([
        *Path II: Planar `Riesel-61` Silicon*\
        $p_61 = 2^61 - 2^54 + 1$ Systolic Array:\
        - `3×4` split -> exact `12` `DSP48E2`/PE;\
        - *`0`-Mul `122b` Wire Reducer:*\
          two `14b` `0`-gate wire concats;\
        - `68b` lazy MAC (`128` deep + sat. fold);\
        - Fanout `1`, $rho_"wire" prop M^0$ (`6.65%`).
      ]),
    )
  },
  caption: [Eliminating 1D slot crossbars and multi-hundred-MB KSK caches on both commodity `INT8` AI accelerators (`Path I`) and custom planar systolic FPGA/ASIC silicon (`Path II`) via $p_61$ + $C_127^((7))$ Matrix-FHE.],
) <overviewfig>

*Approach and contributions.* Gentry and Lee (`2025/1935`) [GL25] recently showed that multivariate polynomial trace contraction replaces homomorphic matrix rotations with dense modular GEMMs over $R'_q = ZZ_q [I, X, Y, W] slash chevron.l I^2 + 1, X^n - I, Y^n - I, Phi_p (W) chevron.r$. Directly pairing $n = 256$ tiles with $p_61 = 2^61 - 2^54 + 1$, however, hits an algebraic snag: $Phi_17 (W)$ is *inert* modulo $p_61$ ($ord_17 (p_61) = 16$), while full $Phi_127 (W)$ ($phi.alt(127) = 126$) inflates $N_"RLWE"$ to `64,512` (`3.17 GB` `Switch_big` KSK and prime-127 Rader FFTs). We resolve this tension and co-design both software/AI-accelerator and custom RTL datapaths (@overviewfig), tagging evaluation claims in §5–§7 `[Measured]` (a result file in the artifact contains the number), `[Synthesized]`, `[Reported]` (from a run whose raw output is not archived in the artifact), `[Mechanized]`, or `[Modeled]`; algebraic constants in §2–§4 are exact-integer outputs of `spikes/ozaki_subring_matrix_boot_spike.py` unless a Lean theorem is cited:

1. *Riesel-61 Triple Alignment (§2, `[Mechanized]`):* We show why $p_61 = 2^61 - 2^54 + 1 = 127 dot 2^54 + 1$ uniquely outperforms Mersenne $2^61 - 1$ (which lacks $2^27$ NTT roots and $sqrt(-1)$), 64-bit Goldilocks (zero 64-bit lazy guard bits, `16` DSPs/PE), and generic RNS primes by combining $v_2(p_61 - 1) = 54$, primitive 4th and 127th roots in $FF_(p_61)$, multiplier-free wire reduction, and a 7-bit (`128`-MAC) lazy guard band.
2. *Index-7 Gaussian-Period Subring $C_127^((7))$ Matrix-FHE (§3):* Restricting $W$ to $cal(O)_M = ZZ[zeta_127]^(H_7)$ ($deg_W = 18$, odd conductor $127$) shrinks $N_"RLWE"$ by $7.00 times$ to `9,216` (`36` $256 times 256$ matrices/ct), avoids the public subring-splitting attack on power-of-two $Phi_(2^k) (W)$ (`gl_pow2_phi_rlwe_projection`, mechanized on the toy instance $R_8[W] slash (W^4+1)$), avoids the $2^52.52$ noise explosion of the non-monogenic power suborder $ZZ[eta_0]$ (`239` in the normal period basis), and compiles $W$-transforms into an exact $18 times 18$ shift-circulant `BAT` matrix with *zero Rader FFTs*.
3. *Ozaki-II Coprime-Byte `int8` CRT and the $H_"max" <= 511$ Bound (§4, `[Mechanized]` CRT injectivity + exact-integer spike checks):* Using `OZAKI_M8` (`8` bytes) and `OZAKI_M17` (`17` bytes ending at `181`, `ozaki_crt8_and_crt17_injective`), we cut $256 times 256$ `INT8` GEMM calls by `2.00×` (`28b`) and `3.76×` (`p61`), extract CRT wrap $k in [0, 17]$ deterministically in 16-bit fixed-point ($0.0381 + 0.0331 < 0.50$), and show by exact integer arithmetic (`ozaki_subring_matrix_boot_spike.py`, Suite 2; not mechanized) that block-hoisted `int32` accumulation over `OZAKI_M18` is governed not by CRT range ($H_"CRT" = "2,348"$) but by the $m_0 = 256$ signed residue bound $H_"max" = 511$.
4. *Multiplier-Free 122-Bit Reducer and 68-Bit Lazy Systolic RTL (§5–§6, `[Synthesized]` + `[Measured]`):* We implement `p61_wire_reducer.v`, `p61_systolic_pe.v`, and `p61_systolic_tile_4x4.v`, proving 122-bit wire-concatenation soundness for a Lean 4 model of the reducer (`reduceP61_eq_mod`, `reduceP61_eq_3way_of_lt_sq`) alongside exact fold bounds (`riesel_series_exact_domain`, `reduce_p61_u128_and_lazy_guard_bounds`, `ovf127_prefold_sound_and_no_wrap` in `DeepSoundness.lean`), enforcing hardware 128-MAC protection via a live 7-bit `mac_guard_cnt_q` counter and `ovf == 127` pre-fold (`K = 512` max-norm burst checked in cosimulation), and confirming `0` mismatches across `110,661` Verilator reducer vectors and Yosys `xcup` synthesis (`0` `$mul` in reducer, `12` `DSP48E2`/PE asserted; `889` `FDRE`/PE; data-net fanout `1` on all `2,328` PE-to-PE mesh bits).
5. *Dual-Architecture CPU Shootout & Accelerator Rooflines (§7):* Compiled Rust AVX2 plaintext-domain modular GEMM kernels for a 36-matrix $C_127^((7))$ block on an Intel Core `i9-12900` (`22` of `24` hardware threads) run in *`54.44 ms` (`Ozaki-M8 q28`) / `85.17 ms` (`Lazy-128 p61`) / `130.87 ms` (`Ozaki-M17 p61`) `[Reported]`* versus an extrapolated `3,990.77 ms` in-repo `N = 8192` NTT key-switch proxy (`30.5×–73.3×` kernel-level ratio), paired with `[Modeled]` `TPU v6e` (`13.93 ms` per $4096^2$ matmul) and `ASAP7` (`44.94 mm²`, `6.65%` wire congestion) rooflines.

= The Riesel-61 Prime and Prime Design Space

Selecting a native modulus for unified Matrix-FHE, succinct sumcheck/PCS verification, and systolic silicon exposes sharp incompatibilities across standard 61–64-bit primes (@primetbl):

- *Why Mersenne-61 ($2^61 - 1$) fails FHE & NTT transforms:* Although $2^61 - 1$ reduces via a single 61-bit end-around carry, $(2^61 - 1) - 1 = 2(2^60 - 1)$ has 2-adic valuation $v_2(p - 1) = 1$. Consequently, $FF_(2^61 - 1)$ *lacks $2^27$ (and even $2^2 = 4$) multiplicative roots of unity*: $I = sqrt(-1)$ does not exist in $FF_(2^61 - 1)$ (blocking Gentry–Lee's Gaussian split $ZZ_p [I] tilde.equiv FF_p^2$), and power-of-two radix-2 NTTs are impossible without quadratic extension overhead.
- *Why 64-bit Goldilocks ($2^64 - 2^32 + 1$) penalizes systolic MACs:* Because $p_"GL" > 2^63$, adding even two unreduced 64-bit residues overflows a 64-bit wire, eliminating lazy accumulation headroom inside 64-bit registers and requiring `16` `DSP48E2` (`27 × 18` unsigned) slices per $64 times 64$ FPGA multiplier (vs. `12` for 61-bit operands). Moreover, $p_"GL" equiv 114 (mod 127)$ has order $ord_127 (p_"GL") = 126$, so $zeta_127 in.not FF_(p_"GL")$ and $Phi_127$ stays irreducible modulo $p_"GL"$.
- *Why $p_61 = 2^61 - 2^54 + 1 = 127 dot 2^54 + 1$ hits the triple sweet spot:*
  1. *High 2-adicity & exact root structure:* $v_2(p_61 - 1) = 54 >= 27$ supports radix-2 NTTs up to $2^54$, while $FF_(p_61)^times$ natively contains $I = 3^((p_61 - 1) slash 4) = $ `0x1f3c9519fc8bc162` ($I^2 + 1 equiv 0$, `i_p61_sq_add_one_mod`) and primitive 127th root $eta_127 = 3^(2^54) = $ `0x1215bd67366f1ee6` (`eta127_root_spec`, `eta127_primitive_order_127` in `Riesel61.lean`).
  2. *Multiplier-free shift-add-sub reduction:* Using $2^61 equiv 2^54 - 1 (mod p_61)$ and $127 dot 2^54 equiv -1 (mod p_61)$, 122-bit products reduce via two disjoint wire concatenations and five 65-bit addends with *zero DSP multipliers* (§5).
  3. *68-bit lazy MAC guard band & `99.22%` PRG density:* Leaving 3 bits below 64 (and 7 bits in a 68-bit PE register) absorbs `128` unreduced products per modular fold, while $p_61 slash 2^61 = 127 slash 128 = 99.21875%$ `[Modeled]` lets an on-tile `ChaCha12`/`AES-CTR` header (not implemented in `rtl/`) stream `evk.a` at `~0.992` accepted elements per 61-bit sample, i.e. `1` element/cycle behind a small skid FIFO with `>= 1/127` over-provisioning (`-50%` off-chip KSK bandwidth).

#figure(
  tbl(
    (1.45fr, 0.55fr, 0.85fr, 0.72fr, 0.72fr, 1.05fr),
    [*Prime Family*], [*$v_2(p-1)$*], [*$I, zeta_127 in FF_p$?*], [*FPGA DSPs*], [*Lazy Guard*], [*Hardware Reducer*], table.hline(),
    [Mersenne $2^61 - 1$], [`1`], [No / No], [`12`], [`7b` (`128`)], [1-add (no $2^27$ NTT!)],
    [Goldilocks $2^64 - 2^32 + 1$], [`32`], [Yes / No], [`16`], [`0b` in `64b`], [32b shift-add-sub],
    [Solinas $2^61 - 2^21 + 1$], [`21`], [Yes / No], [`12`], [`7b` (`128`)], [3-term shift (`<2^27` NTT)],
    [2×31b RNS ($17 r_ell 2^16 + 1$)], [`16`], [Yes / $Phi_17$], [`2×4`], [`2b` in `32b`], [16b Mont. (`VPU` mul)],
    [*Riesel $p_61 = 2^61 - 2^54 + 1$*], [*`54`*], [*Yes / Yes*], [*`12`*], [*`7b` (`128`)*], [*`0`-mul wire concat*],
  ),
  placement: top,
  caption: [Comparison of candidate prime substrates across NTT 2-adicity, Gentry–Lee root availability, UltraScale+ `DSP48E2` count per PE, lazy guard headroom, and reduction logic.],
) <primetbl>

*Why 2D systolic GEMMs bypass the $omega_FF = 9 slash 4$ scalar barrier, and the `F076` NTRU secret trap.* A recent claimed result (`F107`/`F379` [F379], November 2026; unrefereed and not independently verified here) states that over *every* field $FF$, square $n times n$ matrix multiplication has border rank $>= n^(9 slash 4)$ and requires $>= ceil(n^(9 slash 4) slash 2)$ scalar multiplications (`131,072` at $n = 256$), while any batch of $J$ length-$N$ linear transforms over $K$ requires $Omega(J N sqrt(log_2 N))$ circuit gates. If correct, this rules out Cohn–Umans / self-dual normal-basis FHE embeddings (`2026/1592` [IKOS26]) from ever achieving ring dimension $N_"ring" = n^(2 + o(1))$. The claimed bound counts *scalar gates*: on a physical 2D systolic array of $n times n$ PEs (`TPU v6e` `MXU` or our planar `p61` tile), streaming standard $n^3$ matrix multiplication executes in *$O(n) = 256$ pipelined clock cycles* on strictly local nearest-neighbor wires with zero Strassen routing overhead.

== Two TPU VPU hazards on $p_61$ & the `F076` NTRU falsifier

Before introducing Gaussian-period subrings and Ozaki-II CRT, we note three algebraic hazards we uncovered on $p_61$ and NTRU matrix keys:
1. *The 7-bit Solinas shedding trap on naive `VPU` reduction:* Because $p_61 = 2^61 - 2^54 + 1$ has exponent gap $61 - 54 = 7$ bits (unlike Goldilocks's 32-bit gap), folding a ~135-bit `8 × 8` byte-limb diagonal sum on a scalar/vector `VPU` requires $ceil((135 - 61) slash 7) = 11..12$ sequential shift-subtract passes (`[Modeled]` `~88` `u32` ops/coeff vs. `48` for two 31-bit Montgomery primes $q_ell = 17 r_ell 2^16 + 1$). In §4.2, `MXU-BAT` Ozaki-II reconstruction reduces this to at most *`3` Riesel passes* (`[Modeled]`), while in §5 our custom RTL `p61_wire_reducer` collapses all 9 upper slices in *1 combinational stage* via wire concatenation.
2. *Alternative greenfield pure-quintic prime `p_R46_inert3`:* For verifiable FHE (`vFHE`) over $p_61$, $p_61 equiv 4 (mod 5)$ makes $x |-> x^5$ invertible on $FF_(p_61)$ and $FF_(p_61^5)$ (`p61_pow5_sub_one_coprime_5`, `d_inv5_spec`) and uses trinomial $"B61Ext5" = FF_(p_61)[X] slash (X^5 - X - 5)$ (`reduceB61Ext5Deg8_eq_polyRem`). Where a pure binomial $X^5 - 2$ with 4-mul diagonal Frobenius, 3-adic cyclotomic inertia ($p equiv 5 mod 9$), and invertible $x^3$ Poseidon2 are jointly desired, our sieve identified $p_"R46" = 17665 dot 2^46 + 1 = 2^60 + 2^56 + 2^54 + 2^46 + 1$ ($v_2 = 46$).
3. *Ultraflat Littlewood polynomials (`F076`) can leak NTRU autocorrelations (toy evidence):* `F076` (an unrefereed claimed result, not independently verified here) states the existence of $f in {plus.minus 1}^N$ with $(1 - epsilon) sqrt(N) <= abs(f(z)) <= (1 + epsilon) sqrt(N)$ on $abs(z) = 1$, giving optimal NTRU decryption norm $norm(f^(-1))_"can" approx 1 slash sqrt(N)$. However, $f(X) f(X^(-1)) = N + delta(X)$ with $norm(delta)_2 <= (2 epsilon + epsilon^2) N << N$. The congruence $N h(X) h(X^(-1)) equiv g(X) g(X^(-1)) - delta(X) h(X) h(X^(-1)) (mod q)$, an inhomogeneous linear congruence in the real subfield $cal(O)_(K^+)$, is mechanized slot-wise over $ZZ$ in `f076_ultraflat_ntru_autocorrelation_leak` (`CryptanalysisFalsifiers.lean`); in a toy experiment (`ozaki_subring_matrix_boot_spike.py`, Suite 4, $N = 16$, $q = 41$) a small Kannan-LLL call recovered $(f bar(f), g bar(g))$ for the tested ultraflat key and for `0/8` random Littlewood keys. Gentry–Szydlo would then recover $(f, g)$. We therefore recommend using ultraflat polynomials only as *public* preconditioning multipliers ($kappa <= (1 + epsilon) slash (1 - epsilon)$), never as secret keys.

= Gaussian-Period Subring $C_127^((7))$ Matrix-FHE

== Resolving the $Phi_17$ vs. $Phi_127$ dimension trap

In Gentry–Lee Matrix-FHE [GL25], an encryption of $2 deg_W$ integer matrices in $M_n (ZZ_t)$ lives over the secret ring $R_W = ZZ[I, X] slash (I^2 + 1, X^n - I) times.o_ZZ cal(O)_W$, which is an integral domain of RLWE degree $N_"RLWE" = 2 n deg_W$ iff $gcd(4 n, cond(cal(O)_W)) = 1$.
- *Why power-of-two $Phi_(2^k) (W)$ is broken:* Choosing $cal(O)_W = ZZ[W] slash (W^(2^(k-1)) + 1)$ violates $gcd(4 n, 2^k) = 1$. Mechanized in `CryptanalysisFalsifiers.lean` (`gl8_pow2_cyclotomic_four_public_roots`, `gl_pow2_phi_rlwe_projection`), the public roots $rho_r = X^((2n slash 2^(k-1))(2r + 1))$ split RLWE without the secret key into $2^(k-1)$ degree-$2n$ instances (far below the target dimension; mechanized for $R_8[W] slash (W^4+1)$).
- *Why $Phi_17$ stalls on $p_61$ and full $Phi_127$ bloats `KSK`s:* Modulo $p_61$, $p_61 equiv 3 (mod 17)$ has multiplicative order $16$, so $Phi_17 (W)$ stays irreducible ($16 times$ `MXU` companion-matrix blowup). Conversely, $Phi_127 (W)$ splits completely ($phi.alt(127) = 126$), but at $n = 256$ sets $N_"RLWE" = 2 dot 256 dot 126 = "64,512"$, inflating `Switch_big` evaluation keys to `[Modeled]` `3,170.9 MB` (`6,341.8 MB` paired Shoup) and forcing prime-127 Rader FFTs.

#definition("Gaussian-period subring Matrix-FHE", src: [`ozaki_subring_matrix_boot_spike.py`])[
  Let $K = QQ(zeta_127)$ with $Gal(K slash QQ) = chevron.l sigma : zeta_127 |-> zeta_127^3 chevron.r tilde.equiv C_126$. For $h mid 126$, let $H_h = chevron.l 3^(d_W) mod 127 chevron.r$ ($abs(H_h) = h, d_W = 126 slash h$) and $cal(O)_M = C_127^((h)) = ZZ[zeta_127]^(H_h)$ with normal integral Gaussian-period basis $eta_j = sum_(u in H_h) zeta_127^(3^j u)$ ($0 <= j < d_W$) [PP25, HLS+26]:
  - *`TPU v6e` ($n = 256$):* $h = 7 => d_W = 18$ ($C_127^((7))$), $N_"RLWE" = 2 dot 256 dot 18 = "9,216"$ (`7.00×` smaller than $Phi_127$), packing *`36` exact $256 times 256$ integer matrices* (`2,359,296` scalar slots) per ciphertext.
  - *`TPU v5e` ($n = 128$):* $h = 3 => d_W = 42$ ($C_127^((3))$), $N_"RLWE" = 2 dot 128 dot 42 = "10,752"$, packing `84` exact $128 times 128$ matrices per ciphertext.
]

Because $gcd(4 n, 127) = 1$, $ZZ[I, X] slash (I^2 + 1, X^n - I) times.o_ZZ cal(O)_M tilde.equiv ZZ[zeta_(4n)] times.o_ZZ cal(O)_M$ is the full ring of integers of an irreducible field. Moreover, whereas $Phi_127$ splits into linear slots modulo an auxiliary 28-bit RNS prime $q$ only when $q equiv 1 (mod 127)$ (`1/126` of primes), $C_127^((7))$ splits completely into 18 linear $FF_q$-slots whenever $(q mod 127) in H_7$ (`7/126` of primes, e.g., $q_28 = "268,280,833"$).

== Mandatory normal period basis (`239` vs. $2^52.52$ monomial blowup)

#falsifier("monomial power-basis suborder explosion", src: [`ozaki_subring_matrix_boot_spike.py:Suite 1` (run-time output; not archived)])[
  Writing $C_127^((7))$ naively as a univariate quotient $ZZ[W] slash (Psi_18 (W))$ via the minimal polynomial $Psi_18 (W) = W^18 + W^17 + 4 W^16 + dots + "1,048,576"$ of $eta_0$ fails catastrophically:
  1. *Non-maximal suborder:* $[cal(O)_M : ZZ[eta_0]] = abs(det V) approx 2^181.75$, missing nearly the entire integral lattice and breaking ideal factorizations at primes dividing the index.
  2. *`52.52`-bit noise explosion:* Reducing $W^(18+s) mod Psi_18 (W)$ produces bilinear $ell_infinity$ noise expansion *`6,467,567,504,850,945`* (`2.71 × 10^13×` worse than the normal Gaussian-period basis!).
]

In the normal Gaussian-period basis ${eta_0, dots, eta_17}$, complex conjugation $zeta_127 |-> zeta_127^(-1) = zeta_127^(3^63)$ is the exact half-turn shift $eta_j^* = eta_((j+9) mod 18)$, Galois automorphisms are exact cyclic shifts, and $eta_i eta_j = sum_(k=0)^17 c_(i,j,k) eta_k$ has *exact bilinear $ell_infinity$ expansion factor* $gamma_eta (C_127^((7))) = 239$ (`7.90` bits, vs. `251` = `7.97` bits in full $Phi_127$, @basisfig).

== Closed-form $18 times 18$ shift-circulant `BAT` transform (`0` Rader FFTs)

Let $omega_k = sum_(u in H_7) eta_127^(3^k u) mod q in FF_q$ ($0 <= k < 18$) denote the 18 slot evaluations. Because 7 diagonal terms collide at $zeta_127^0 = 1$ in $eta_i eta_i^*$ while off-diagonal terms sum nontrivial $H_7$-orbits across $Gal(K slash QQ)$ of trace $-1$, the Galois trace pairing satisfies:
$ Tr_(M slash QQ) (eta_i dot eta_j^*) = sum_(l=0)^17 omega_((i+l) mod 18) omega_((j+9+l) mod 18) = 127 delta_(i,j) - 7. $

#theorem("analytical shift-circulant W-transforms", src: [paper proof; numerically checked in `ozaki_subring_matrix_boot_spike.py:Suite 1`])[
  Over any ring $ZZ_q$ with $127 in ZZ_q^times$ and $(q mod 127) in H_7$, the forward slot evaluation $U_W$ and exact inverse `Encode` transform $U_W^(-1)$ are $18 times 18$ shift-circulants:
  $ (U_W)_(l, j) = omega_((l + j) mod 18), quad (U_W^(-1))_(j, l) = 127^(-1) (omega_((j + l + 9) mod 18) - 7) mod q. $
]

_Proof._ Since $sum_(j=0)^17 eta_j = -1$, any vector $x$ with $y = U_W x$ satisfies $sum_(l=0)^17 y_l = -sum_(j=0)^17 x_j$. Multiplying $y_l$ by $omega_((j+l+9) mod 18) - 7$ and summing over $l$ yields $sum_i x_i (127 delta_(i,j) - 7) - 7 sum_l y_l = 127 x_j - 7 sum_i x_i + 7 sum_i x_i = 127 x_j$. $square$

Offline, $U_W$ and $U_W^(-1)$ compile via `CROSS` Basis-Aligned Transformation (`BAT`) [TLZ+26] into preknown `72 × 72` ($K=4$) or `144 × 144` ($K=8$) `uint8` matrices executed in a single `MXU` pass with *zero prime-127 Rader FFTs and zero `XLU` shuffles*.

== Subring matrix bootstrapping & adaptive `HKS` / `KLSS` `Switch_big`

Specializing matrix bootstrapping and `Switch_big` relinearization from full $Phi_127$ to $cal(O)_M = C_127^((7))$ unlocks three multiplicative reductions (all figures in this list are `[Modeled]`):
1. *`49×` smaller auxiliary ring in `2026/956` [CGK+26]:* High-precision `CtS`/`StC` batches slice ciphertexts along an auxiliary variable $V$ and applies Hermitian transpose $(W <-> V)$ in 3 key-switches. Replacing $Phi_127 (W) times.o Phi_127 (V)$ ($deg = 126^2$) with $cal(O)_M (W) times.o cal(O)_M (V)$ ($deg = 18^2$) preserves exact trace linearity $Tr_(M slash QQ)(a b^*) = 127 hat(A) hat(B)'^top - 7(hat(A) bold(1))(hat(B)' bold(1))^top$, shrinks $R_"aux"$ by *$7^2 = 49 times$* (`8,128,512 -> 165,888` scalars), and eliminates prime-127 Rader FFTs on both axes.
2. *`6.68×` smaller online `SHIP` pool in `2026/811` [ST26]:* Low-depth `SHIP` bootstrapping consumes only 6 levels (`log_2(Q P) approx 214..244` bits; by interpolation of standard power-of-two RLWE tables this is near the 128-bit boundary at $N_"RLWE" = "9,216"$, and no lattice-estimator run for $ZZ[zeta_(4n)] times.o C_127^((7))$ is included, so the security level is not estimated). Moving $d_W$ from `126` to `18` cuts online plaintexts per $Y$-slice from `254` to `38` (`4,034 -> 578` unfactored), while sparse secrets $s_"sp" = sum_(e=0)^(h-1) c_e X^(u_e) eta_(v_e)$ apply $eta_(v_e)$ publicly to $A mod q_0$ with zero encrypted $W$-axis `HMux`.
3. *Lexicographic `(limb, w_slot)` `VMEM` tiling & `HKS` vs. `KLSS` crossover (@ksktbl):* Although whole `Switch_big` keys (`226.5–704.6 MB`) exceed `TPU v6e`'s `32 MiB` `VMEM`, `KeyInnerProd` in the 3D-NTT domain is pointwise across `("limb", w)`: holding a single `3.0–6.0 MiB` `(limb, w)` KSK slice stationary in `VMEM` across a batch of $B$ ciphertexts, fusing `ModDown` across $"ksk"_1$ and $"ksk"_2$ (`-50%` `ModDown` 3D-NTTs), and switching from Hybrid Key Switching (`HKS`) at shallow depth ($L <= 10$) to `KLSS` [XAKP26] at deep levels ($L >= 18$) keeps `Switch_big` strictly compute-bound.

#figure(
  tbl(
    (1.25fr, 0.85fr, 1.05fr, 0.85fr, 1.05fr, 0.72fr),
    [*Circuit Depth ($n=256$)*], [*`HKS` KSK*], [*`HKS` 3D-NTT (`MXU`)*], [*`KLSS` KSK*], [*`KLSS` 3D-NTT (`MXU`)*], [*Winner*], table.hline(),
    [Shallow ($L = 5$)], [*`704.6 MB`*], [`56` (*`1,984 GOPS`*)], [`805.3 MB`], [`42` (`3,614 GOPS`)], [*`HKS`* (`1.8×`)],
    [Medium ($L = 18$)], [`2,415.9 MB`], [`192` (`6,803 GOPS`)], [*`1,610.6 MB`*], [*`100` (`6,520 GOPS`)*], [*`KLSS`* (`1.5×`)],
    [Bootstrappable ($L = 38$)], [`5,335.2 MB`], [`424` (`15,024 GOPS`)], [*`2,415.9 MB`*], [*`190` (`10,559 GOPS`)*], [*`KLSS`* (`2.2×`)],
  ),
  placement: top,
  caption: [`[Modeled]` depth-adaptive `Switch_big` crossover on `TPU v6e` ($p = 17$ RNS baseline; `KLSS` uses 61-bit special limbs $K = 8$ vs. $K = 4$ data limbs).],
) <ksktbl>

#figure(
  kind: image, supplement: [Figure],
  {
    set text(size: 7.3pt)
    set par(justify: false)
    panel([
      *Basis Noise Expansion $log_2 gamma$ & `Switch_big` KSK Footprint ($n = 256$):*\
      #v(3pt)
      #grid(columns: (1.55fr, 1.9fr, 0.95fr), row-gutter: 4pt, column-gutter: 5pt,
        [$C_127^((7))$ Normal Period Basis], [#box(width: 15%, height: 6.5pt, fill: rgb("#16a34a"), radius: 1pt)], [`7.90 b` (`239`)],
        [Full $Phi_127$ Power Basis], [#box(width: 16%, height: 6.5pt, fill: rgb("#2563eb"), radius: 1pt)], [`7.97 b` (`251`)],
        [$ZZ[eta_0]$ Monomial Suborder], [#box(width: 100%, height: 6.5pt, fill: rgb("#dc2626"), radius: 1pt)], [`52.52 b` (`6.5e15`)],
      )
      #v(4pt)
      #line(length: 100%, stroke: 0.4pt + luma(190))
      #v(3pt)
      #grid(columns: (1.55fr, 1.9fr, 0.95fr), row-gutter: 4pt, column-gutter: 5pt,
        [Full $Phi_127$ Paired-Shoup KSK], [#box(width: 100%, height: 6.5pt, fill: luma(145), radius: 1pt)], [`6,341.8 MB`],
        [$C_127^((7))$ Raw KSK (`7×` dim)], [#box(width: 18%, height: 6.5pt, fill: rgb("#2563eb"), radius: 1pt)], [`453.0 MB`],
        [$C_127^((7))$ PRG-`a` + Compact Shoup], [#box(width: 9%, height: 6.5pt, fill: rgb("#16a34a"), radius: 1pt)], [`226.5 MB` (`28×`)],
      )
    ])
  },
  placement: top,
  caption: [Top: Bilinear $ell_infinity$ noise expansion across $W$-ring bases. Bottom: `[Modeled]` `Switch_big` KSK reduction combining $C_127^((7))$ with PRG-seeded `evk.a` and Compact-Shoup (`NPUFHE`).],
) <basisfig>

= Ozaki-II Coprime-Byte CRT and Exactness Bounds

== Coprime-byte `int8` GEMM decomposition (`OZAKI_M8` & `OZAKI_M17`)

In Gentry–Lee `ct × ct`, all four trace contractions $(b_u cstar b_v, b_u cstar a_v, a_u cstar b_v, a_u cstar a_v)$ pack into one dense $(512 times 256) times (256 times 512)$ modular matrix product per $(plus.minus, W"-slot", "limb")$. Rather than executing $K^2 = 16$ (`28–31b`) or $64$ (`p61`) byte-limb schoolbook GEMMs, we adapt *Ozaki Scheme II* [OUI25]: reduce centered inputs $A, B in (-q slash 2, q slash 2]^(256 times 256)$ modulo $s$ pairwise-coprime byte moduli $m_0 > m_1 > dots > m_(s-1)$ ($m_t <= 256$) into symmetric signed `int8` residues $A_t, B_t in [-128, 127]$ (mapping $+128 mod 256 |-> -128 equiv +128 (mod 256)$). Each integer dot product $C_(r,c) = (A B)_(r,c)$ satisfies $abs(C_(r,c)) <= n floor(q slash 2)^2$ and is uniquely determined modulo $M_s = product_(t=0)^(s-1) m_t$ whenever $2 n floor(q slash 2)^2 < M_s$.

#theorem("Ozaki 8-byte and 17-byte CRT injectivity", src: [`crt_unique_of_pairwise_coprime`, `ozaki_crt8_and_crt17_injective`])[
  Define the canonical coprime-byte bases (aligned identically between Lean 4 `crt17Moduli` and Rust `OZAKI_M17`):
  - `OZAKI_M8` $= [256, 255, 253, 251, 247, 241, 239, 233]$ ($log_2 M_8 = 63.58$);
  - `OZAKI_M17` $= text("OZAKI_M8") union [229, 227, 223, 211, 199, 197, 193, 191, 181]$ ($log_2 M_17 = 132.69$).
  Both lists are pairwise coprime; `M8` covers all centered 28-bit RNS products ($q <= "327,654,485" approx 2^28.29$) in *`8` `int8` GEMMs* (`2.00×` fewer than `16`; range bound checked by exact integer arithmetic in the spike; the Lean certificate covers coprimality of both bases and the `M17` range), and `M17` strictly dominates $2 dot 256 dot ((p_61 - 1) slash 2)^2 approx 2^128.98$ (with `3.71` bits of centered slack, and `2.71` bits over unsigned $256 (p_61 - 1)^2 approx 2^129.98$), executing exact $p_61$ GEMMs in *`17` `int8` GEMMs* (`3.76×` fewer than `64`).
]

== MXU-BAT conversion and deterministic 16-bit quotient $k$

Running 133-bit multiprecision Garner/CRT divisions on `TPU v6e`'s `7.17 TOPS` `VPU` would stall for a `[Modeled]` `449.2 µs` per block. Instead, we map *both* CRT conversions onto tiny preknown `MXU-BAT` GEMMs:
1. *Forward `17 × 8` `MXU-BAT` mod:* Precompute the `136-byte` signed `int8` matrix $W_(t,b) = (2^(8b) mod_(plus.minus) m_t)$. Multiplying $W$ by the 8 unsigned bytes of $A + 2^60$ on the `MXU` produces bounded integers $abs(tilde(R)_t) <= 8 dot 128 dot 255 = "261,120"$, reduced to $[-128, 127]$ by one 32-bit Barrett shift (`4` VPU ops).
2. *Deterministic 16-bit fixed-point wrap $k$:* From `int32` inner products $C'_t$, compute single-byte $u_t = ((C'_t mod m_t) (M_17 slash m_t)^(-1)) mod m_t in [0, m_t - 1]$. Exact Shenoy–Kumaresan reconstruction writes $C = sum_(t=0)^16 u_t (M_17 slash m_t) - k M_17$, where $sum_t u_t slash m_t = k + C slash M_17$ ($k in [0, 17]$). Because $abs(C) slash M_17 <= 2^(127.98 - 132.69) = 0.0381$, approximating $1 slash m_t$ by 16-bit integers $tilde(w)_t = nround(2^16 slash m_t)$ incurs total error $<= sum_(t=0)^16 (m_t - 1) 2^(-17) = 0.0291 <= 17 dot 255 dot 2^(-17) = 0.0331$. Since $0.0381 + 0.0331 = 0.0712 < 0.50$,
   $ k = floor(frac(2^15 + sum_(t=0)^16 u_t tilde(w)_t, 2^16)) in {0, 1, dots, 17} $
   is deterministic and bit-exact (margin argument above; checked in the spike, not mechanized, and not the path used by the Rust benchmark, which uses Garner) (using symmetric $u_t in [-m_t slash 2, m_t slash 2]$ halves the weight error to $0.0166$ with $k in [-9, 9]$). Stacking $(u_0, dots, u_16, k) in [0, 255]^18$ feeds a single `8 × 18` (`144-byte`) `uint8` `MXU-BAT` GEMM followed by at most `3` Riesel shift-subtract passes (`[Modeled]` VPU time `449.2 µs` → `90.0 µs`, `5.0×`, for `+6.4%` MXU ops). Placing even modulus $m_0 = 256$ first also aligns with Ren's persistent residue-domain `Ozaki-II` tensor-mode chains [Ren26]: while floating-point `RnsDrop` introduces rounding error unsuitable for exact mod-$p_61$ FHE, combining centered $m_0 = 256$ residues with an $18 -> 17$ `MXU-BAT` mod-$p_61$ table keeps multi-axis $X -> Y -> W$ contractions inside `int8` `VMEM` planes without 64-bit `VPU` materialization.

== Block-hoisted `int32` accumulation and the $H_"max" <= 511$ bound

When multiplying large encrypted block matrices ($4096 times 4096 = 16 times 16$ tiles of $256^2$, or $16384^2$ at $H = 64$), summing $H$ inner-product blocks *inside `int32` Ozaki-II CRT accumulators* before running one backward CRT reconstruction and one fused `Switch_big` amortizes both VPU work and KSK HBM traffic by $H$. Auditing this hoist exposes two exact capacity limits (@ozakitbl):

#lemma("tight block-hoisted int32 & CRT bound H_max = 511", src: [`ozaki_subring_matrix_boot_spike.py:Suite 2`])[
  1. *`M17` CRT ceiling ($H <= 13$):* At $n = 256$, $2 H n (p_61 slash 2)^2 < M_17$ holds only for $H <= floor(2^(132.69 - 128.98)) = 13$. Hoisting $H = 16$ requires appending `179`: `OZAKI_M18` $= text("OZAKI_M17") union [179]$ ($log_2 M_18 = 140.18$, CRT range $H_"CRT" = floor((M_18 - 1) slash (2 n floor(p_61 slash 2)^2)) = "2,348"$).
  2. *Signed `int32` channel cliff at $H = 512$:* CRT dynamic range alone ($H_"CRT" = "2,348"$) *overstates* safe `int32` hoisting! On channel $m_0 = 256$, symmetric `int8` residues lie in $[-128, 127]$ with worst-case product $(-128) times (-128) = "16,384"$. Across $H$ blocks of inner dimension $n = 256$, non-overflow of signed `int32` requires $H dot 256 dot 128^2 <= 2^31 - 1$, pinning the exact hardware limit:
     $ H_"max" = min(H_"CRT", floor((2^31 - 1) slash "4,194,304")) = min("2,348", 511) = 511. $
     At $H = 511$, $abs(C) slash M_18 + epsilon_16 <= 0.110 + 0.035 = 0.145 < 0.50$, so 16-bit quotient extraction remains bit-exact across all $H in [1, 511]$ (covering $H = 16$ and $H = 64$ with $> 7.9 times$ margin, whereas $H = 512$ hits $2^31$ and overflows `int32`).
]

#figure(
  tbl(
    (1.05fr, 0.55fr, 0.75fr, 0.95fr, 0.95fr, 1.05fr),
    [*CRT Basis*], [*`int8` GEMMs*], [*$log_2 M_s$*], [*CRT Limit $H_"CRT"$*], [*`i32` Limit $H_"i32"$*], [*Safe Hoist $H_"max"$*], table.hline(),
    [`OZAKI_M8` (`28b`)], [`8` (vs 16)], [`63.58`], [`1` ($q <= 2^28.29$)], [`511`], [`1` (unhoisted)],
    [`OZAKI_M9` (`+229`)], [`9` (vs 16)], [`71.41`], [`340` (@ `28b`)], [`511`], [*`340`* ($H=16,64$ OK)],
    [`OZAKI_M17` (`181`)], [`17` (vs 64)], [`132.69`], [`13` (@ `p61`)], [`511`], [`13` ($H=1$ OK; $<16$)],
    [*`OZAKI_M18` (`+179`)*], [*`18` (vs 64)*], [*`140.18`*], [`2,348` (@ `p61`)], [*`511`* ($m_0=256$)], [*`511`* ($H=16,64$ OK)],
  ),
  placement: top,
  caption: [Exact Ozaki-II coprime-byte dynamic-range and signed `int32` accumulator limits at tile size $n = 256$. `OZAKI_M9`/`OZAKI_M18` are analysed in the spike only; the Rust benchmark implements `OZAKI_M8` and `OZAKI_M17`.],
) <ozakitbl>

= Multiplier-Free 122-Bit Riesel-61 Reducer & Lean Proofs

== Wire-concatenation datapath (`rtl/p61_wire_reducer.v`)

On custom FPGA/ASIC silicon, naive iterative folding of a 122-bit product $x = a dot b$ via $2^61 equiv 2^54 - 1 (mod p_61)$ sheds only $61 - 54 = 7$ bits per pass (9 serial stages). Instead, iterating the congruence produces the exact telescoping identity for $j in {0, dots, 8}$ (`telescoping_suffix_sum_identity`):
$ 2^(61 + 7j) equiv 2^54 - sum_(m=0)^j 2^(7m) (mod p_61), quad 127 dot 2^54 equiv -1 (mod p_61). $
Partitioning $x_"hi" = x >> 61$ (61 bits) into nine 7-bit slices $u_0, dots, u_8$ ($u_8 <= 31$) and forming the nine suffix sums $s_m = sum_(j=m)^8 u_j <= 1047 < 2^11$ (`11` bits exact, `suffixSumP61_lt_2048`) swaps the double sum into $x equiv x_"lo" + s_0 dot 2^54 - sum_(m=0)^8 s_m 2^(7m) (mod p_61)$.

*Zero-gate wire concatenation inside a multiplier-free reducer.* Because every $s_m$ occupies at most `11` bits while even indices $2k$ ($0, 14, 28, 42, 56$) and odd indices $2k+1$ ($7, 21, 35, 49$) are spaced by *`14` bits*, the 9-term weighted sum packs into *two zero-gate wire concatenations* (`dEvenWire`, `dOddWire` in `Riesel61.lean`; lines 58–75 of `p61_wire_reducer.v`, @pefig):
$ D_"even" = {s_8 [4:0], 3'b 0, s_6, 3'b 0, s_4, 3'b 0, s_2, 3'b 0, s_0}, quad D_"odd" = {4'b 0, s_7 [7:0], 3'b 0, s_5, 3'b 0, s_3, 3'b 0, s_1, 7'b 0}. $
Splitting $s_0 = 127 q_127 + r_127$ ($q_127 in [0, 8], r_127 in [0, 126]$) via one 8-bit Mersenne-7 adder (`rq = (s0 & 0x7f) + (s0 >> 7) >= 127`), the combinational reducer computes the 5-operand signed 65-bit sum:
$ z_"raw" = x_"lo" + (r_127 << 54) - q_127 - D_"even" - D_"odd". $
We emphasize precise hardware terminology: `D_even` and `D_odd` are *zero-gate* wire concatenations, while the full `p61_wire_reducer` module (8-stage 11-bit suffix-sum ripple + 65-bit 5-operand adder + canonical select) is *multiplier-free* (`0` `$mul` cells and `0` `DSP48E2`s asserted by `synth_check.ys`; `219` estimated UltraScale+ LCs / `1,526` generic gates as reported by Yosys `0.70` `stat`, `[Synthesized: validation/results/rtl_synth_check.log]`).

#figure(
  kind: image, supplement: [Figure],
  placement: top, scope: "parent",
  {
    set text(size: 7.4pt)
    set par(justify: false, leading: 0.36em)
    grid(
      columns: (1.05fr, 1.35fr, 1.35fr),
      gutter: 5pt,
      panel([
        *Stage 1: `3 × 4` Unsigned DSP Split*\
        $A[60:0] = a_0 (21"b") + a_1 (20"b") 2^21 + a_2 (20"b") 2^41$\
        $B[60:0] = b_0 (16"b") + b_1 (15"b") 2^16 + b_2 (15"b") 2^31 + b_3 (15"b") 2^46$\
        #v(2pt)
        Infers *exact `12` `DSP48E2`s* (`27×18` unsigned ports, `0` LUT mults) -> registered `pp_00_q..pp_23_q`.
      ]),
      panel([
        *Stage 2: Multiplier-Free `p61_wire_reducer`*\
        Recombine `prod_122[121:0]` -> split `x_lo`, `u0..u8` -> `11b` suffix sums `s8..s0` (`<= 1047`):\
        - `0`-gate wire concats `d_even`, `d_odd` (`14b` slots);\
        - Mersenne-7 `s0 = 127*q127 + r127`;\
        - `raw_z = x_lo + (r127<<54) - q127 - d_even - d_odd`;\
        - Constant-time mux -> `prod_red_s2_q in [0, p61)`.
      ]),
      panel([
        *Stage 3: `68b` Guard MAC & Counter/Sat. Fold*\
        `psum_e_out[67:0]` absorbs `128` MACs (`0` loop mod):\
        - *Live 7b `mac_guard_cnt_q` (`==127`)* + *`ovf == 127`* pre-fold ($127 dot 2^61 equiv p_61 - 128$, `0` wrap @ $K=512$);\
        - *Readout Fold:* `folded_s = lo + (ovf<<54) - ovf` in `[-127, 2*p61 + 2^54)` -> 4-way canonical `[0, p61)`.
      ]),
    )
  },
  caption: [Three-stage pipelined datapath of `rtl/p61_systolic_pe.v` and `rtl/p61_wire_reducer.v`. North$->$South ports register in 1 cycle; West$->$East `psum` chaining traverses 3 pipeline stages per column.],
) <pefig>

== Mechanized Lean 4 soundness and fold-bound characterization

#theorem("universal 122-bit wire-reducer soundness", src: [`wire_concat_eq_arith_suffix_sums`, `reduceP61_spec`, `reduceP61_eq_mod`, `reduceP61_eq_3way_of_lt_sq`])[
  1. For all $x_"hi" in NN$, bitwise OR concatenations `dEvenWire` and `dOddWire` equal the arithmetic polynomials $D_"even", D_"odd"$ (`lor_shiftLeft_eq_add` at offset 14).
  2. For *every* 122-bit integer $x < 2^122$, `reduceP61Raw x` lies strictly in $(-2 p_61, 2 p_61)$ (`reduceP61Raw_quot_and_bounds`), and 4-way canonical `reduceP61 x` equals $x mod p_61$ (`reduceP61_eq_mod`).
  3. On all field products $x = a b < p_61^2$ (`mul_lt_p61_sq`, `mul_lt_two_pow_122`), `reduceP61Raw x` tightens to $(-p_61, 2 p_61)$, so the 3-way select `{z + p61, z, z - p61}` equals $x mod p_61$ (`reduceP61_eq_3way_of_lt_sq`).
]

#lemma("68-bit readout fold and u128 series-reducer bounds", src: [`DeepSoundness.lean` (`riesel_series_exact_domain`, `reduce_p61_u128_and_lazy_guard_bounds`, `ovf127_prefold_sound_and_no_wrap`), `p61_systolic_pe.v`, `benches/src/lib.rs`])[
  1. *Hardware 68-bit lazy-guard readout (`p61_systolic_pe.v`):* For any 68-bit register value with `acc_lo in [0, 2^61 - 1]` and `acc_ovf in [0, 127]`, the single-stage fold `folded_s = acc_lo + (acc_ovf << 54) - acc_ovf` satisfies $-127 <= text("folded_s") <= 2 p_61 + 2^54 - 130 < 3 p_61$. While inputs with `acc_ovf == 127` and `acc_lo >= p61` exceed $2 p_61$ (refuting a naive `< 2 p_61` bound), the 4-way canonical multiplexer (`< 0 ? +p61 : >= 2*p61 ? -2*p61 : >= p61 ? -p61 : id`) reduces every 68-bit state to $[0, p_61)$ (checked by Verilator cosimulation; the readout mux is not mechanized). The Stage-3 pre-fold is mechanized: `ovf127_prefold_sound_and_no_wrap` states that for every `base_acc` $< 2^68$ and `prod_red` $< p_61$, replacing `base_acc` by `(base_acc mod 2^61) + (p61 - 128)` when `base_acc / 2^61 == 127` keeps the sum with `prod_red` below $2^68$ and leaves it unchanged modulo $p_61$.
  2. *Software `u128` path (`reduce_p61_u128` -> `reduce_p61_lt_2p61sq` in `benches/src/lib.rs`):* For any $x in [0, 2^128)$, writing $h = floor(x slash 2^61) < 2^67$ and $ell = x mod 2^61 < 2^61$, the first fold $x_1 = ell + (h << 54) - h$ satisfies
     $ 0 <= x_1 <= (2^61 - 1) + (2^67 - 1)(2^54 - 1) < 2^121.01 < p_61^2. $
     The series reducer then forms the shift-only Mersenne-7 quotient $q = u + floor((u + c_1) slash 127)$, computes $z = (r << 54) + c_0 + 2 p_61 - q$ in `u64`, and applies `z1 = z >= 2*p61 ? z - 2*p61 : z` and one final conditional `- p61`. `riesel_series_exact_domain` proves, for a `u64`-wrapping Lean model `reduceP61SeriesU64` of this function, that it returns exactly $x mod p_61$ (and a value $< p_61$) for every $x < X_"max" = 2 p_61^2 + (2^54 - 1) p_61 - 1 approx 2.0079 p_61^2$, a domain that contains $[0, 2 p_61^2 - p_61 - 1)$ and hence all products and 128-deep lazy folded sums ($< 2^122.01$); `rejects_riesel_series_exact_boundary` shows the model returns a wrong residue at $x = X_"max"$. `reduce_p61_u128_and_lazy_guard_bounds` proves that the composed model `reduceP61U128` (the first fold followed by `reduceP61SeriesU64`) equals $x mod p_61$ for every $x < 2^128$, together with $37 p_61^2 < 2^128$ and $65 (p_61 - 1)^2 < 2^128 < 66 (p_61 - 1)^2$ (the `u128` lazy-dot ceiling).
]

Formalization boundary: `Riesel61.lean` mechanizes a Lean model of the RTL's 9-slice suffix-sum reducer (`reduceP61`, `reduceP61_3way`) and `DeepSoundness.lean` (`riesel_series_exact_domain`) a `u64`-wrapping Lean model of the Rust series-quotient path; both models are hand-transcribed (no RTL-to-Lean or Rust-to-Lean extraction), and the Rust path is additionally checked on 50,012 corner and random vectors (including the $2 p_61^2 - 2 p_61$ boundary) in `bench_hfhss.rs`. All Lean results are checked with Lean `v4.36.0`.

= Planar Systolic Tile RTL and Wire Conservation

== Guard-band saturation and systolic chaining skew

In `rtl/p61_systolic_pe.v` and `rtl/p61_systolic_tile_4x4.v`, each PE decomposes $61 times 61$-bit multiplication into a `3 × 4` grid of `21/20/20 × 16/15/15/15`-bit unsigned products, deterministically inferring *12 `DSP48E2` slices* (`192` per `4 × 4` tile) with zero spillover into LUT multipliers (@rtltbl).

To prevent silent modulo-$2^68$ wraparound when stationary accumulation exceeds $K = 128$ MACs or under mixed West$->$East chain schedules, Stage 3 combines a *live 7-bit MAC guard counter* (`mac_guard_cnt_q[6:0]`, asserting `cnt_fold` at `7'd127` to fold `psum_e_out` into `{7'd0, canon_acc_out}` before the 128th MAC) with *hardware guard-band saturation pre-folding*: whenever `guard_sat = &base_acc[67:61]` (`ovf == 127`), the PE uses the exact Riesel-61 congruence $127 dot 2^61 = 128 p_61 - 128 equiv p_61 - 128 (mod p_61)$ (`OVF127_FOLD`) to fold `base_acc` below $2^62$ (`ovf <= 1`) in the same cycle before adding `prod_red_s2_q`, checked bit-exact against `__uint128_t` across 65 bursts (`4,860` MACs) including $K = 512$ at max norm $(p_61 - 1)^2$ (`rtl/tb_p61_pe.cpp`, `[Measured: validation/results/tb_p61_pe.log]`). When operating in West$->$East systolic partial-sum chaining mode (`chain_mode = 1`), `psum_w_in` is registered through `psum_w_s1_q`, `psum_w_s2_q`, and `psum_e_out`, establishing an exact *3-cycle column skew* across horizontal PE hops (vs. 1-cycle North$->$South activation skew).

#figure(
  placement: top, scope: "parent",
  tbl(
    (1.92fr, 0.58fr, 0.72fr, 0.72fr, 0.72fr, 1.02fr, 1.06fr),
    [*RTL Module (`rtl/`, Yosys `0.70` `xcup`)*], [*Red. `$mul`*], [*`DSP48E2`*], [*`FDRE` FFs*], [*`CARRY4`*], [*`xcup` LUT2..6 / Est. LCs*], [*Verilator `5.054` Cosim*], table.hline(),
    [`p61_wire_reducer` (`122b -> 61b` comb.)], [*`0`*], [*`0`*], [`0`], [`96`], [`333` LUT / *`219` LC*], [`110,661` vecs, *`0` err*],
    [`p61_systolic_pe` (`1` PE, incl. `7b` guard cnt)], [*`0`*], [*`12`*], [`889`], [`226`], [`1,338` LUT / *`1,000` LC*#super[§]], [`4,860` MAC (`K=512`) + `1k` chain, *`0` err*],
    [`p61_systolic_tile_4x4` (`16` PEs)], [*`0`*], [*`192`*], [`14,224`], [`3,616`], [`21,376` LUT / *`15,952` LC*], [`0` latches (asserted); data fanout `1` (`2,328` mesh bits)],
    [*Modeled `640`-PE Array (`40` tiles, `VU47P`)*], [`0`], [`7,680` (`85.1%`)], [`568,960`], [`144,640`], [`855,040` LUT (`65.6%`) / `638,080` Est. LC], [`[Modeled]` linear scale-up of the `4×4` tile; `~34%` LUT slack on 1 `VU47P`, no P&R],
  ),
  caption: [`[Synthesized: validation/results/rtl_synth_check.log]` Yosys `0.70` Virtex UltraScale+ (`xcup`) resource counts from `stat -tech xilinx` (`+61 / +171 / +2,736` `INV` cells; `1,526` generic gates in `p61_wire_reducer`); `synth_check.ys` asserts only the `$mul`, `DSP48E2`, PE-instance and latch counts. `[Measured: validation/results/tb_p61_pe.log]` Verilator `-Wall` lint (`0` warnings) and differential cosimulation against `__uint128_t` reference arithmetic. #super[§]Standalone PE; inside the tile each PE maps to `1,336` LUT / `997` LC, so the tile LUT count is `32` below `16 ×` the standalone PE (cross-boundary optimisation). Row 4 is `[Modeled]`. No timing closure, fmax or place-and-route was performed.],
) <rtltbl>

== Scale-invariant bisection wiring & East-border `vFHE` fusion

Every inter-PE cut in `p61_systolic_tile_4x4` is point-to-point: in the un-flattened tile netlist after `proc; opt`, all `2,328` PE-to-PE mesh bits and every other data bit have fanout `<= 1`, and only `clk` and `rst_n` fan out to the `16` PEs (`[Synthesized: validation/results/rtl_tile_fanout.log]`; this check is a one-off Yosys JSON pass, not part of `synth_check.ys`; `0` latches asserted by `synth_check.ys`). The wire model uses `138` unidirectional wires per PE boundary (`SYSTOLIC_PE_BOUNDARY_WIRES = 62 + 68 + 8` in `systolic_tile_wire_model.py`: a 61-bit operand plus valid, a 68-bit partial sum, and 8 control bits); the RTL PE ports carry `126` North$->$South bits (two 61-bit operands plus 4 control bits) and `68` West$->$East bits. Across an $M times M$ array with $w_"PE"$ wires per PE boundary, bisection wire density is:
$ rho_"systolic" (M) = frac(w_"PE" M, M dot L_"PE") = frac(w_"PE", L_"PE") prop M^0, quad "vs." quad rho_"global" (M) = frac(128 M^2, M dot L_"PE") = frac(128 M, L_"PE") prop M. $
Note a methodological distinction: measuring perimeter I/O (`1,798` bits) on a single `4 × 4` tile trivially reflects linear boundary construction; the meaningful architectural property is that $rho_"systolic" (M)$ remains constant as $M$ scales to `64 × 64 = 4,096` PEs (`[Modeled]` `6.65%` of `ASAP7`'s `41.75` usable M2–M7 tracks/µm at $w_"PE" = 138$, vs. `395.0%` for a global butterfly, @congfig, assuming the model's PE side length; no placed-and-routed PE exists).

== Pre-P&R reflex gates (`INV-1`–`INV-6`) and 4-mode PE reuse

Earlier automated OpenROAD and FPGA attempts, whose run logs are not part of this artifact and which `systolic_tile_wire_model.py` encodes as failure archetypes (`518k` DRC violations on `Nangate45`, `-140.7 ns` WNS on `Sky130`, `148%` LUT4 overflow on `ECP5`), motivate checking wire conservation before placement. Our synthesis script (`rtl/synth_check.ys`) asserts `INV-4` and `INV-6` directly; `INV-3` was checked once on the tile netlist (`validation/results/rtl_tile_fanout.log`); `INV-1`, `INV-2` and `INV-5` are evaluated by the analytical wire model (`systolic_tile_wire_model.py`) on hand-entered metrics (@invtbl):

#figure(
  tbl(
    (0.82fr, 1.35fr, 1.15fr, 1.35fr),
    [*Gate ID*], [*Static Netlist Metric*], [*Rejection Threshold*], [*Value (`S` = asserted by `synth_check.ys`, `M` = modeled)*], table.hline(),
    [`INV-1`], [Bisection track util. $eta_"wire"$], [$eta_"wire" > 0.70$], [*`0.0665` (`ASAP7`) / `0.0843` (`SG13`)* `M`],
    [`INV-2`], [Asymptotic perimeter scaling], [$B_"cut" (M) in omega(M)$], [*`138 M` wires ($O(M)$ exact)* `M`],
    [`INV-3`], [Max internal data-net fanout], [$F_"max" > 16$], [*`1` on all `2,328` PE-to-PE bits (`clk`/`rst_n`: `16`)*, one-off JSON pass],
    [`INV-4`], [Word `$mul` / `DSP48E2` & SRAM], [Reducer `$mul > 0`], [*`0` in red.; `12` `DSP48E2`/PE* `S`],
    [`INV-5`], [FPGA LUT & SLR `SLL` cap], [$U_"LUT" > 75%, U_"SLL" > 25%$], [*`65.6%` LUT (`640` PE), `14.6%` SLL* `M`],
    [`INV-6`], [Transparent latches / borrow], [`$_DLATCH_* > 0`], [*`0` latches (`889` `FDRE`/PE)* `S`],
  ),
  placement: top,
  caption: [Six pre-P&R invariants: `INV-4`/`INV-6` asserted by `synth_check.ys` on `p61_systolic_tile_4x4` (`[Synthesized: validation/results/rtl_synth_check.log]`); `INV-3` from a one-off fanout pass (`validation/results/rtl_tile_fanout.log`); `INV-1`, `INV-2`, `INV-5` evaluated in the analytical wire model.],
) <invtbl>

`[Modeled]` Four execution modes are designed to time-share the same planar array without auxiliary permutation networks (only the MAC datapath is implemented in `rtl/`): (1) *Gentry–Lee `M_n(ZZ_(p_61))` GEMMs* (`ct × pt` in `0` key-switches; `ct × ct` in `4` traces + hoisted `Switch_big`); (2) *2-step systolic short-axis DFTs* ($8 times 16$ for $n = 128$, $18 times 18$ shift-circulant for $C_127^((7))$) + Osiris round-robin limb-interleaved `BConv` [ER26] + `HAWK` `FW-KDS` [HAWK25] + `50%` North-border PRG `evk.a` expansion; (3) *`Matrix-HSS` custodian share GEMMs*; and (4) *East-border producer-consumer `EinSumcheck` + `BAT`-Ajtai `vFHE` tap fusion* (@vfhetbl). During `ct × ct`, the integer relation $A dot B = Q_"quot" q_ell + R_"rem"$ in $ZZ^(2n times 2n)$ already resides in `VRegs`/East-border accumulators: binding outer multilinear weights $bold(w)_x, bold(w)_y$ via `BAT` (`[Modeled]` `< 1.6%` of FHE `MXU` ops) and committing byte-decomposed $R_"rem"$ via an additively homomorphic `MXU` `BAT`-Ajtai MSIS matrix $A_"MSIS"$ avoids `VPU` Poseidon2 S-box stalls (`~1,000` `u32` ops/felt). *Explicit Ajtai soundness gate:* Byte-limb MSIS commitment binds $r = sum_(k=0)^3 r_k 2^(8k) mod q_ell$ *only if* both $r_k in [0, 255]$ (via a batched 256-entry `Shout` lookup) and canonical non-wrap $sum_k r_k 2^(8k) < q_ell$ are enforced so a malicious prover cannot open two distinct byte decompositions of the same residue.

#figure(
  tbl(
    (1.95fr, 0.78fr, 0.85fr, 0.85fr, 0.85fr),
    [*On-Chip `vFHE` Mode (`TPU v6e` `[Modeled]`)*], [*Extra HBM*], [*Prove / Blk*], [*FHE + Prove*], [*Overhead*], table.hline(),
    [0. Unverified Gentry–Lee FHE Baseline], [`0.0 MB`], [`0.0 µs`], [`329.0 µs`], [`1.00×`],
    [1. Unfused HBM Spill + `VPU` Poseidon2], [`671.1 MB`], [`14,507.5 µs`], [`14,836.5 µs`], [`45.10×` (VPU)],
    [2. Fused `VMEM` `EinSumcheck` + Poseidon2], [`0.0 MB`], [`548.1 µs`], [`877.1 µs`], [`2.67×`],
    [*3. Fused `VMEM` + `MXU` `BAT`-Ajtai (`100%`)*], [*`0.0 MB`*], [*`289.6 µs`*], [*`618.6 µs`*], [*`1.88×` (`24×` faster)*],
    [4. Fused `BAT`-Ajtai + `2%` Audit Sample], [`0.0 MB`], [`9.3 µs`], [`338.3 µs`], [`1.03×` (`+2.8%`)],
  ),
  placement: top,
  caption: [`[Modeled]` single-chip verifiable `vFHE` proving overhead per $256^2$ block on hoisted $4096^2$ Matrix-FHE (`B=32, M=16`).],
) <vfhetbl>

= Evaluation

We separate `[Reported]` compiled CPU kernel timings, `[Synthesized]`/`[Measured]` RTL results (raw logs archived under `validation/results/`), and `[Modeled]` TPU/GPU and ASIC/FPGA rooflines.

== `[Reported]` CPU plaintext-domain modular GEMM kernels

@gemmtbl reports compiled Rust (`rustc 1.99`, AVX2 `vpmovzxbw` + `vpmaddwd` on an Intel Core `i9-12900`, `22` of `24` hardware threads, `16 GiB` cgroup) timings of plaintext-domain modular GEMM kernels on a single $256 times 256$ product (`16,777,216` MACs, verified bit-exact against `u128` schoolbook before timing) and on `36` such products (the per-ciphertext GEMM workload of a $C_127^((7))$ trace block: `2,359,296` entries = `37.75 Mbit` @ `16b`/slot, `603,979,776` modular MACs, using the Lean-certified `OZAKI_M17` list ending at `181`; the same random operands are reused for all `36`; no encryption, trace, $W$-transform or `Switch_big` is included) against a cost proxy for slot-based evaluation: `256` in-repo single-prime `N = 8192` 3-digit automorphism key-switches on random inputs per matrix (a lower bound on the `1,536` rotations of `JKLS18`; independent key-switches, no baby-step/giant-step schedule), timed once and scaled ×36. The binary is `benches/src/bin/bench_hfhss.rs`; its output for this run is not archived, so every figure in @gemmtbl is `[Reported]`.

#figure(
  placement: top, scope: "parent",
  tbl(
    (2.15fr, 0.78fr, 0.85fr, 0.82fr, 0.78fr, 0.78fr, 0.82fr),
    [*Kernel (`36 × 256×256` $C_127^((7))$ Block, `[Reported]`)*], [*`1`-Mat `1T`*], [*`36`-Mat `1T` (= `36 ×` col. 1)*], [*`36`-Mat `22T`*], [*`GMAC/s` (`22T`)*], [*Pt `Gbps`*], [*vs. NTT-KS proxy*], table.hline(),
    [*`Ozaki-II` 8-Byte Coprime CRT (`q28 = 268,435,399`; generic 28-bit prime, not $C_127^((7))$-splitting)*], [*`9.670 ms`*], [`348.10 ms`], [*`54.44 ms`*], [*`11.09`*], [*`0.693`*], [*`73.3×`* (`67.4×` 1T)],
    [*`Lazy-128` Multiplier-Free `u128` GEMM (`p61`)*], [*`11.163 ms`*], [`401.88 ms`], [*`85.17 ms`*], [*`7.09`*], [*`0.443`*], [*`46.9×`* (`58.3×` 1T)],
    [*`Ozaki-II` 17-Byte Coprime CRT (`p61`, `OZAKI_M17`)*], [`26.005 ms`], [`936.17 ms`], [*`130.87 ms`*], [*`4.62`*], [*`0.288`*], [*`30.5×`* (`25.0×` 1T)],
    [Naive Schoolbook `u128 % p61` GEMM], [`96.168 ms`], [`3,462.05 ms`], [—], [`0.17` (1T)], [—], [—],
    [In-repo `N = 8192` NTT 3-digit Aut-KS proxy (`256`/mat, no matrix product, ×36 extrapolated)], [`651.29 ms`], [`23,446.61 ms`#super[†]], [`3,990.77 ms`#super[†]], [`0.15`#super[‡]], [`0.009`#super[‡]], [`1.0×` (reference)],
  ),
  caption: [`[Reported]` compiled Rust modular-GEMM kernel timings (plaintext-domain) on an Intel Core `i9-12900` (`x86_64` AVX2, `22` of `24` hardware threads). Every GEMM output is asserted bit-exact against `u128` modular schoolbook prior to timing; scalar `p61` Lazy-128 dot reaches `0.493 ns/MAC` (`2.25×` over `Mont64` uncontended; `3.08×` on a contended host). `q28 = 268,435,399` $equiv 71 (mod 127)$ is not in $H_7$, so this row is a generic 28-bit kernel rather than an 18-slot $C_127^((7))$ modulus such as `268,280,833`. #super[†]Extrapolated (×36 of one timed batch of `256` key-switches). #super[‡]Equivalent rate; the proxy computes no matrix product.],
) <gemmtbl>

Two microarchitectural insights emerge from @gemmtbl: (1) For 28-bit RNS primes, `Ozaki-II` 8-byte AVX2 CRT (`54.44 ms`, `11.09 GMAC/s`) runs `9.9×` faster than the 1T 61-bit `u128` schoolbook (a different modulus width) and *`73.3×`* below the NTT key-switch proxy (`0.693 Gbps` vs. `0.009 Gbps`); and (2) for direct 61-bit $p_61$ GEMMs on general-purpose CPUs, `Lazy-128` `u128` GEMM (`85.17 ms`, `46.9×`) outperforms `Ozaki-II` 17-byte CRT (`130.87 ms`, `30.5×`) because superscalar CPUs have fast 64-bit `MULX`/`UMULH` multipliers (`1` `u128` MAC vs. `17` byte slices + Garner steps), whereas on `INT8` systolic accelerators (`TPU v6e` `MXU`, `256 : 1` `INT8 : INT32`), `Ozaki-II` 17/18-byte CRT unlocks the `1,836 TOPS` matrix engine.

== `[Modeled]` AI-silicon and open-PDK systolic rooflines

@silicontbl situates our `[Modeled]` `TPU v6e` (`ozaki_subring_matrix_boot_spike.py`), `AWS EC2 F2` (`VU47P`), `IHP SG13G2` (`130 nm`), and `ASAP7` (`7 nm`, `systolic_tile_wire_model.py`) designs against fabricated silicon and published simulations. Clock rates (`125 MHz`, `300 MHz`, `1 GHz`) are assumptions; no static timing analysis or P&R was run on the RTL.

#figure(
  placement: top, scope: "parent",
  tbl(
    (1.85fr, 0.82fr, 0.72fr, 0.72fr, 0.85fr, 0.65fr, 1.25fr),
    [*Accelerator / Architecture*], [*Provenance*], [*Node / Chip*], [*SRAM / VMEM*], [*Die Area / DSP*], [*Power*], [*Matrix-FHE Throughput / Cost*], table.hline(),
    [Intel `HERACLES` (`ISSCC'26`) [GMM+26]], [`[Fabbed]`], [`Intel 3`], [`73 MB`], [`197.0 mm²`], [`~150–250W`], [`39 µs` 64K NTT; 1D slot NoC],
    [`Belfort Velox` / `Zama HPU`], [`[Deployed]`], [`Alveo V80`], [`~55 MB`], [`7 nm` FPGA], [`~150 W`], [`14k–100k` TFHE PBS/s (boolean)],
    [`HAWK` (`MICRO'25`) / `Osiris` (`TACO'26`)], [`[Lit. Sim]`], [`7 nm`], [`210–212 MB`], [`186–247 mm²`], [`98–116 W`], [`2.7 ms` Boot; `30.7%` die in NTT],
    [`JKLS18 + CROSS` (`HPCA'26`) [TLZ+26]], [`[Modeled]`], [`TPU v6e`], [`32 MiB`], [`1,836 TOPS`], [`175 W`], [`~233 ms` / $256^2$ mat (`1,536` auts)],
    [`TPU v6e` Full $Phi_127$ + `8×8` Schoolbook], [`[Modeled]`], [`TPU v6e`], [`32 MiB`], [`6,342 MB` KSK], [`175 W`], [`46.83 ms` / $4096^2$ (`1,468 GMAC/s`)],
    [*`TPU v6e` $C_127^((7))$ + `Ozaki-18` ($H=16$)*], [`[Modeled]`], [`TPU v6e`], [`32 MiB`], [*`226.5 MB` KSK*], [`175 W`], [*`13.93 ms` / $4096^2$ (`4,935 GMAC/s`)*],
    [*`Systolic p61` on `AWS EC2 F2`*], [`[Modeled]`], [`16 nm VU47P`], [`31.2 MiB`], [`576` PEs (`76.6%`; DSPs reserved for shell/PRG, cf. `640`-PE logic-only bound in @rtltbl)], [`91.5 W`], [`23.2 ms` `ct×ct` (`0.71 Gbps`, `14.6%` SLL)],
    [*`Systolic p61` on `IHP SG13G2`*], [`[Modeled]`], [`130 nm` MPW], [`0.25 MiB`], [`33.27 mm²` (`64` PE)], [`0.66 W`], [`7.20 GMAC/s`, `8.43%` wire util.],
    [*`Systolic p61` on `ASAP7` (`4,096` PE)*], [`[Modeled]`], [`7 nm` PDK], [`32.0 MiB`], [*`44.94 mm²`*], [*`31.1 W`*], [*`12.5–17.3 Gbps` `ct×ct`, `6.65%` wire*],
  ),
  caption: [Comparison across fabricated FHE chips, simulated vector-slot ASICs, and our `[Modeled]` `TPU v6e` ($C_127^((7))$ + `Ozaki-II`) and planar `Riesel-61` systolic configurations (`ASAP7` / `SG13G2` / `AWS F2` figures are analytical models; no ASAP7/SG13G2 synthesis, timing or power analysis of the RTL was run).],
) <silicontbl>

#figure(
  kind: image, supplement: [Figure],
  {
    set text(size: 7.3pt)
    set par(justify: false)
    panel([
      *Bisection Wire Track Utilization on `ASAP7` `7 nm` (`41.75` usable M2–M7 tracks/µm, `[Modeled]`):*\
      #v(3pt)
      #grid(columns: (1.55fr, 1.95fr, 0.9fr), row-gutter: 4pt, column-gutter: 5pt,
        [Global Butterfly ($16 times 16 = 256$ PEs)], [#box(width: 25%, height: 6.5pt, fill: rgb("#d97706"), radius: 1pt)], [`98.8%` (cliff)],
        [Global Butterfly ($32 times 32 = "1,024"$ PEs)], [#box(width: 50%, height: 6.5pt, fill: rgb("#dc2626"), radius: 1pt)], [`197.5%` (unroutable)],
        [Global Butterfly ($64 times 64 = "4,096"$ PEs)], [#box(width: 100%, height: 6.5pt, fill: rgb("#991b1b"), radius: 1pt)], [`395.0%` (`4×` over!)],
        [*Planar `p61` Systolic ($16^2 .. 64^2$ PEs)*], [#box(width: 4%, height: 6.5pt, fill: rgb("#16a34a"), radius: 1pt)], [*`6.65%` (invariant!)*],
      )
    ])
  },
  caption: [Diverging bisection routing congestion of spatial butterfly/Beneš crossbars ($rho prop M$) vs. scale-invariant `6.65%` track utilization of our planar nearest-neighbor `p61` systolic array ($rho prop M^0$).],
) <congfig>

On a single rentable `175 W` `TPU v6e` chip (@silicontbl), combining $C_127^((7))$ (`9,216` RLWE degree), block-hoisted `Ozaki-M18` `int32` accumulation ($H = 16$), and PRG-seeded Compact-Shoup `Switch_big` (`226.5 MB` KSK, `3.0 MiB` per `(limb, w)` tile inside `32 MiB` `VMEM`) cuts modeled per-block latency `23.5×` (`2,880.9` $->$ `122.4 µs`), completing an encrypted $4096 times 4096$ matrix multiply in `13.93 ms` (`4,934.9` plaintext `GMAC/s`, `28.2 GMAC/s/W`). Across the broader 5-accelerator commercial fleet on block-hoisted $4096 times 4096$ Gentry–Lee Matrix-FHE (`B = 32, M = 16`, @fleettbl), `TPU v6e` sits right on the `MXU`/`VPU` balance ridge (`254.9 µs` `MXU` vs. `299.5 µs` `VPU`), achieving a modeled `3.0×` higher energy efficiency (`GMAC/s/W`) than `NVIDIA H100 SXM` (`700 W`) and `1.88×` higher than `NVIDIA B200 SXM` (`1,000 W`, dense `INT8` rates without structured `2:4` sparsity, which is inapplicable to uniform RLWE ciphertexts). On `ASAP7` `7 nm`, eliminating global crossbars and `200+ MB` rotation caches yields a modeled `4,096`-PE die of `44.94 mm²` at `31.1 W` (vs. `197 mm²` fabricated `HERACLES` and `247 mm²` simulated `Osiris`, which implement full CKKS pipelines) at `6.65%` bisection track utilization (@congfig), scaling cleanly from open-MPW `IHP SG13G2` (`64` PEs, `0.66 W`, `3.60 Gbps` `Matrix-HSS`) and `AWS EC2 F2` (`576` PEs, `6.48 Gbps` `ct×pt`, `77.8 Gbps` `Matrix-HSS`) to a modeled `136.5 Gbps` `ct×pt` and modeled `0.94–1.37 Tbps` `Matrix-HSS` (a mode not implemented in the RTL) on `ASAP7`.

#figure(
  placement: top, scope: "parent",
  tbl(
    (1.45fr, 0.55fr, 0.78fr, 0.78fr, 0.72fr, 0.82fr, 0.85fr, 0.95fr),
    [*Accelerator (`[Modeled]` `GL-256`)*], [*TDP*], [*`T_MXU` / blk*], [*`T_VPU` / blk*], [*`T_HBM`*], [*Total `Big-T`*], [*Pt Out `Gbps`*], [*Enc. `GMAC/s/W`*], table.hline(),
    [`TPU v5e` (`128×128` MXU)], [`95 W`], [`1,190.1 µs`], [`699.5 µs`], [`111.3 µs`], [`1,272.6 µs`], [`1.65` (`4.46`#super[‡])], [`4.44` (`1.42×` H100)],
    [*`TPU v6e` (`256×256` MXU)*], [*`175 W`*], [*`254.9 µs`*], [*`299.5 µs`*], [*`34.2 µs`*], [*`329.0 µs`*], [*`6.374`*], [*`9.325` (`3.00×` H100)*],
    [`NVIDIA H100 SXM` (dense `INT8`)], [`700 W`], [`236.5 µs`], [`64.1 µs`], [`15.5 µs`], [`245.9 µs`], [`8.527`], [`3.118` (`1.00×`)],
    [`NVIDIA B200 SXM` (dense `INT8`)], [`1000 W`], [`104.0 µs`], [`28.6 µs`], [`6.1 µs`], [*`108.2 µs`*], [*`19.389`*], [`4.964` (`1.59×` H100)],
    [`AMD RX 6750 XT` (`dot4` SIMT)], [`250 W`], [`8,796.1 µs`], [`161.5 µs`], [`114.9 µs`], [`8,829.3 µs`], [`0.238`], [`0.243` (`0.08×` H100)],
  ),
  caption: [`[Modeled]` cross-accelerator `Big-T` roofline per $256^2$ block on hoisted $4096 times 4096$ Gentry–Lee Matrix-FHE ($K=4$ 31-bit RNS baseline, $B=32, M=16$; `10.3 µs` per $256^2$ matrix on `TPU v6e`). #super[‡]At native `GL-128` ($p=51$).],
) <fleettbl>

#figure(
  placement: top, scope: "parent",
  tbl(
    (1.55fr, 0.65fr, 0.82fr, 0.78fr, 0.85fr, 0.78fr, 0.82fr, 0.92fr),
    [*Planar `p61` Target (`[Modeled]`)*], [*Dim $n$*], [*`ct×pt` Lat.*], [*`ct×pt` `Gbps`*], [*`ct×ct` Lat.*], [*`ct×ct` `Gbps`*], [*`HSS` `Gbps`*], [*`EinSumcheck` Tax*], table.hline(),
    [`IHP SG13G2` (`64` PE @ `125 MHz`)], [$n = 64$], [`55.05 ms`], [`0.300`], [`501.19 ms`], [`0.033`], [`3.600`], [`+6.25%` MAC, `0 B`],
    [`IHP SG13G2` (`64` PE @ `125 MHz`)], [$n = 128$], [`440.40 ms`], [`0.150`], [`2,761.7 ms`], [`0.024`], [`1.800`], [`+3.12%` MAC, `0 B`],
    [`AWS EC2 F2` (`576` PE @ `300 MHz`)], [$n = 64$], [`2.55 ms`], [`6.480`], [`23.20 ms`], [`0.712`], [`77.76`], [`+6.25%` MAC, `0 B`],
    [`AWS EC2 F2` (`576` PE @ `300 MHz`)], [$n = 128$], [`20.39 ms`], [`3.240`], [`127.86 ms`], [`0.517`], [`38.88`], [`+3.12%` MAC, `0 B`],
    [*`ASAP7 7 nm` (`4,096` PE @ `1 GHz`)*], [$n = 64$], [*`0.121 ms`*], [*`136.53`*], [*`0.957 ms`*], [*`17.25`*], [*`1,365.3`*], [`+6.25%` MAC, `0 B`],
    [*`ASAP7 7 nm` (`4,096` PE @ `1 GHz`)*], [$n = 128$], [*`0.841 ms`*], [*`78.51`*], [*`5.275 ms`*], [*`12.52`*], [*`942.1`*], [`+3.12%` MAC, `0 B`],
  ),
  caption: [`[Modeled]` end-to-end latency and retired plaintext throughput across open-MPW (`IHP SG13G2`), cloud FPGA (`AWS F2`), and `7 nm` FinFET (`ASAP7`) systolic arrays ($3$ `p61` limbs, `252` matrices/ct, `0.0%` off-chip KSK HBM stall with `50%` on-tile PRG `evk.a` expansion).],
) <targettbl>

= Related Work, Limitations, and Conclusion

*Related work.* Univariate slot matrix multiplication (`Halevi–Shoup`, `JKLS18` [JKLS18]) requires $O(sqrt(n))$–$O(n)$ Galois rotations; Module-LWE matrix rings (`Mali 2025/972`) suffer $O(d^3..d^4)$ relinearization keys (`90.2 GB` at $d = 256$); and Block-Strassen `SDNB` (`2026/1592` [IKOS26]) is capped at ring degree $>= n^(9 slash 4)$ if the claimed bound of [F379] holds. Gentry–Lee [GL25], Crockett et al. [CGK+26], and Shokri–Tsoutsos [ST26] established multivariate-trace Matrix-FHE and bootstrapping; we fuse them with Gaussian-period subrings [PP25, HLS+26], Ozaki Scheme II [OUI25] and persistent tensor-mode residue chains [Ren26], `CROSS` `BAT` [TLZ+26], and `NPUFHE` Compact-Shoup [Ke+26]. On custom silicon, `HAWK` [HAWK25] and `Osiris` [ER26] optimize vector-slot KDS and limb interleaving, whereas our `Riesel-61` systolic PE eliminates spatial NTT crossbars and reducer DSPs altogether.

*Limitations and engineering boundaries.* (1) *Modeled vs. post-P&R silicon:* `p61_wire_reducer`, `p61_systolic_pe`, and `p61_systolic_tile_4x4` are synthesized in Yosys `0.70` and cycle-checked in Verilator `5.054` (logs in `validation/results/`); no fmax, timing closure, area or power was obtained from the RTL, and the `TPU v6e` (`13.93 ms`) and `ASAP7` (`44.94 mm²`, `31.1 W`) system figures come from analytical `Big-T` and wire-pitch models rather than hand-lowered JAX Pallas kernels or GDSII place-and-route signoff. (2) *Dense tile batching:* Gentry–Lee systolic efficiency requires dense $n times n$ operands ($n in {128, 256}$); single-token autoregressive decoding ($B = 1$) underutilizes `MXU` rows unless requests are batched ($B >= 128..256$). (3) *Right-operand transpose & formalization boundary:* Multiplying two dynamically computed ciphertexts $A dot B$ (unlike $Q K^top$ or pre-transposed weights) requires one homomorphic transpose before $cstar$. Lean 4 (`v4.36.0`) certifies hand-transcribed models of the RTL suffix-sum reducer (`reduceP61`), the Rust series-quotient reducer (`riesel_series_exact_domain`), the Stage-3 `ovf == 127` pre-fold, and the `OZAKI_M8`/`OZAKI_M17` bases; there is no mechanical RTL-to-Lean or Rust-to-Lean equivalence (the Verilator testbench compares the RTL with `__uint128_t`, not with the Lean model), and `OZAKI_M18`, $H_"max" = 511$ and the 16-bit quotient $k$ are not mechanized. (4) *No end-to-end scheme implementation:* the CPU results are plaintext-domain modular GEMM kernels; the $C_127^((7))$ Gentry–Lee encryption ($N_"RLWE" = "9,216"$, the only parameter set this paper uses; analysed, not implemented), trace contraction, `Switch_big` and bootstrapping are analysed and modeled but not implemented, and no lattice-estimator security level is given for this ring.

*Conclusion.* Aligning prime selection ($p_61 = 2^61 - 2^54 + 1$), cyclotomic subring geometry ($C_127^((7))$), coprime-byte `int8` CRT (`Ozaki-II` with $H_"max" <= 511$), and multiplier-free wire-concatenation RTL turns homomorphic matrix multiplication into a native, routing-flat workload across CPUs (`30.5×–73.3×` kernel-level ratio against an NTT key-switch proxy), AI TensorCores/MXUs, and planar systolic silicon.

#heading(numbering: none)[References]
#{
  set text(size: 7.3pt)
  set par(justify: false, leading: 0.37em, spacing: 2.5pt, hanging-indent: 1.55em)
  let refs = (
    [[AE26] Google DeepMind, "Accelerating Homomorphic Encryption on TPUs with AlphaEvolve", arXiv:2605.14718, May 2026.],
    [[CGK+26] E. Crockett, C. Gentry, H. Kim, Y. Lee, Y. Lee, "Efficient Bootstrapping in Fully Homomorphic Encryption for Matrix Arithmetic", IACR ePrint 2026/956, 2026.],
    [[ER26] A. Ebel, B. Reagen, "Osiris: A Systolic Approach to Accelerating Fully Homomorphic Encryption", ACM TACO 23(1), Mar 2026.],
    [[F379] "The Matrix Multiplication Exponent is Nine Fourths" and "The Logarithmic Exponent of Finite Fourier Transforms" (items `F107`, `F379` of the OpenAI Math Corpus), unrefereed manuscripts without an archival identifier, Oct–Nov 2026.],
    [[GL25] C. Gentry, Y. Lee, "Fully Homomorphic Encryption for Matrix Arithmetic", IACR ePrint 2025/1935, Oct 2025.],
    [[GMM+26] H. Golder, S. Mathew et al. (Intel Corp.), "HERACLES: 8192-Way SIMD Programmable Scalable Fully-Homomorphic Encryption SoC in Intel 3 CMOS", IEEE ISSCC, Feb 2026.],
    [[HAWK25] "HAWK: Fully Homomorphic Encryption Accelerator with Fixed-Word Key Decomposition Switching", 58th IEEE/ACM MICRO, pp. 1719–1734, Oct 2025.],
    [[HLS+26] Y. He, S. Ling, Y. Shi, B. H. M. Tan, H. Wang, A. S. Yang, "Fully Homomorphic Encryption on the Ring of Gaussian Periods", IACR ePrint 2026/927, May 2026.],
    [[IKOS26] E. İzbudak, K. Kaytancı, F. Özbudak, E. Savaş, "Sub-Cubic Homomorphic Matrix Multiplication via Self-Dual Normal Bases", IACR ePrint 2026/1592, 2026.],
    [[JKLS18] X. Jiang, M. Kim, K. Lauter, Y. Song, "Secure Outsourced Matrix Computation and Application to Neural Networks", ACM CCS 2018.],
    [[KCK+23] J. Kim et al., "SHARP: A Short-Word Hierarchical Accelerator for Robust and Practical Fully Homomorphic Encryption", ISCA 2023.],
    [[Ke+26] C. Ke et al., "NPUFHE: An Efficient CKKS Execution System for Ascend NPUs", arXiv:2611.29353, Nov 2026.],
    [[KKK+22] J. Kim et al., "BTS: An Accelerator for Bootstrappable Fully Homomorphic Encryption", ISCA 2022.],
    [[MU21] L. de Moura, S. Ullrich, "The Lean 4 Theorem Prover and Programming Language", CADE 2021.],
    [[OUI25] K. Ozaki, Y. Uchino, T. Imamura, "Ozaki Scheme II: A GEMM-Oriented Emulation of Floating-Point Matrix Multiplication Using an Integer Modular Technique", arXiv:2504.08009, Apr 2025.],
    [[Ovc+25] D. Ovchinnikov et al. (Cornami), "Resource Estimation of CGGI and CKKS Scheme Workloads on FracTLcore Computing Fabric", arXiv:2510.16025, Oct 2025.],
    [[PP25] C. Peikert, Z. Pepin, "Vive Galois! Part I: Optimal SIMD Packing and Packed Bootstrapping for FHE", IACR ePrint 2025/1760, Sep 2025.],
    [[Ren26] X. Ren, "You Only Convert Twice: Ozaki Scheme II for Chained Tensor Mode Products", arXiv:2610.05059, Oct 2026.],
    [[SFA+22] N. Samardzic et al., "CraterLake: A Hardware Accelerator for Efficient Unbounded Computation on Encrypted Data", ISCA 2022.],
    [[ST26] P. Shokri, N. G. Tsoutsos, "Low-Depth Bootstrapping for Matrix-Native Homomorphic Encryption", IACR ePrint 2026/811, 2026.],
    [[TLZ+26] J. Tong et al., "CROSS: Leveraging ASIC AI Chips for Homomorphic Encryption", IEEE HPCA 2026 (ePrint 2026/160); "MORPH", ACM/IEEE DAC 2026.],
    [[XAKP26] Z. Xu, J. Adivarahan, R. Kannan, V. K. Prasanna, "FPGA Acceleration of Fully Homomorphic Encryption with Adaptive Key Switching", arXiv:2609.09423, Sep 2026.],
  )
  for r in refs {
    par(r)
  }
}
