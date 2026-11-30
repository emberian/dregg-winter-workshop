# Alternative Algebraic Substrates, Decomposition Subrings & Epoch-Folded Verifiable FHE

**Executable companion**: [`spikes/subring_and_epoch_vfhe_pricing.py`](../spikes/subring_and_epoch_vfhe_pricing.py) (`python3 spikes/subring_and_epoch_vfhe_pricing.py`). Tags follow the README; `[Simulated]` is a check a spike executes.

This note evaluates three structural questions for verifiable homomorphic encryption (`vFHE`) and threshold encrypted state machines:

1. **Power-of-Two / Galois-Ring `vFHE` Revisited (`2025–2026` Subrings & Foldable Codes)**: Does combining abelian cyclotomic / Gaussian-period subrings ([Peikert–Pepin `2025/1760`]; [He et al. `2026/927`]), polylogarithmic Galois-ring BaseFold commitments ([Wu et al. `2025/1767`]), division-free base-valued prefix sumcheck folding, and power-of-two BFV/LWR rescaling overturn the prime-field advantage of 61-bit Riesel/Crandall arithmetic?
2. **Quintic Challenge Extensions (`B61Ext5`) over 61-Bit Primes**: How does mod-5 residue structure govern binomial irreducibility $X^5 - \xi$, diagonal Frobenius automorphisms, and invertible Poseidon2 S-boxes $x^\alpha$ across $p_{61} = 2^{61} - 2^{54} + 1$ versus $p \equiv 1 \pmod 5$ 61-bit Solinas/Riesel/Crandall primes?
3. **Epoch-Folded `vFHE` ([Chen `2025/1905` *Symphony*] $\times$ `HoistedB61`)**: Can we fold $T \in \{64, 256\}$ encrypted `Dark-GDN` / `BFV` steps—including hoisted integer BEHZ rescale witnesses and smudged threshold partial-decryption witnesses—into a single epoch-end PCS opening *without* embedding Fiat–Shamir hashes inside SNARK circuits, and what does the folded epoch cost under the model, set beside the step breakdown of our earlier single-server prototype?

## Target and status

The substrate results of §1–2 and the two seams of §3.2 are settled, and the parts that are finite statements are
`[Mechanized]`:

| Result | Lean statement |
|---|---|
| `X^5 - X - 5` is irreducible over `GF(p61)` | `x5_x_5_irreducible_fp61` (with `x5_x_5_no_root_mod_p61`, `x5_x_5_no_linear_factor`, `x5_x_5_no_quadratic_factor`; `lean/Hfhss/SilentPcgAndRevocation.lean`) |
| `|B61Ext5| > 2^304` | `b61ext5_card_gt_2pow_304` (`lean/Hfhss/DarkPouw.lean`) |
| shift-add reduction of the degree-8 product mod `X^5 - X - 5` | `reduceB61Ext5Deg8_eq_polyRem`, `reduceB61Ext5Deg8_euclid_identity` (`lean/Hfhss/Riesel61.lean`) |
| `Fp61Ext5` multiplication laws | `mulFp61Ext5_comm`, `mulFp61Ext5_one`, `mulFp61Ext5_left_distrib` (`lean/Hfhss/DeepSoundness.lean`) |
| `2025/1767` char-2 bug and the Teichmüller repair | `wu2025_char2_bug_and_teichmuller_fix` (`lean/Hfhss/CryptanalysisFalsifiers.lean`) |
| `u64` wrap breaks `ct × ct` rescaling (`Hole B`) | `hole_b_u64_wrap_counterexample` (`lean/Hfhss/CarryRoundingAndFolding.lean`) |
| Approximate `Π_rg` admits the `Hole B` quotient forgery | `symphony_approx_slack_forgery` |
| `Φ_81` monomial reduction and the exact signed lookup (Theorem 3.1) | `mulPhi81_monomial_reduction_sound`, `phi81_monomial_constant_term_lookup` |

Irreducibility of `Φ_81` over `GF(p61)` is `[Simulated]` (Spike `3A`), not yet a Lean statement; it follows from
`p61 ≡ 2 (mod 9)` having order `54` mod `81`, and stating it is a target. The Galois-ring and prime-candidate cost
comparisons of §1.3 and §2.3 are `[Modeled]` comparisons between our own alternatives.

**Target: the built epoch prover with a machine-checked relation.** The epoch folding of §3 exists only as Lean
lemmas about its pieces and as spike pricing; no prover folds anything. The target is a `Symphony` epoch prover
over `p61 + B61Ext5`, with the exact epoch-wide `D1b` LogUp in place of `Π_rg` alone, one `WhirPcs61` opening per
epoch, and a relation whose statement is the Lean one (the adjoint identity and its epoch soundness for
`Dark-GDN`, `adjoint_projected_gdn_identity` and `adjoint_epoch_soundness_random_vec`, plus the range and
remainder windows above), with the constraint system generated from Lean rather than restated. It is measured
first in the three-process `Dark-GDN` cluster ([`scaling-and-custody-validation.md`](./scaling-and-custody-validation.md));
the design of that epoch is [`crosspollinated-dark-matrix-hss-vfhe.md`](./crosspollinated-dark-matrix-hss-vfhe.md) §3.
Its figures are compared with the model in §3.3 and with our own earlier runs, never read as the model's speedups.

---

## 0. Headline Results (Numbers First)

| Axis | Best Candidate Design | Concrete Numbers (`subring_and_epoch_vfhe_pricing.py`, `[Modeled]`) | Result |
|---|---|---|---|
| **1. $\mathbb{Z}_{2^{64}}$ Subrings + `2025/1767` Foldable PCS vs `p61 + B61Ext5`** ($n = 2^{20}$ table, 128-bit soundness) | Steelmanned $\mathrm{GR}(2^{64}, 24)$ subring commit $\to \mathrm{GR}(2^{64}, 144)$ challenge + $2^4$-ary WHIR + prefix-$b=9$ sumcheck (`2025/1767` char-2 bug repaired via Teichmüller twist) | **`11,683.8` `u64` muls/pos** & **`5,091.7 KiB`** (`28,522.8` & `6,595.5 KiB` on binary BaseFold; **`35,051.5` & `10,064.2 KiB`** on $\mathbb{Z}_{2^{128}}$ when closing `ct × ct` `Hole B`) vs **`181.0` `u64`-eq/pos** & **`310.4 KiB`** on `p61 + B61Ext5` | **[Modeled] The model prices the GR stack at `64.6×–851.8×` more prover `u64` muls and `16.4×–32.4×` larger proofs than `Riesel p61 + B61Ext5`, so we keep the latter.** $\mathbb{Z}_{2^{64}}$ survives only for LWR `ct × pt` + RMFE/VOLE-ZK (no LDE PCS, no `ct × ct`). |
| **2A. Quintic Extension over $p_{61} = 127 \cdot 2^{54} + 1$** | $\mathbb{F}_{p_{61}}[X]/(X^5 - X - 5)$ (`B61Ext5`, $|E| \approx 2^{304.94}$) | $p_{61} \equiv 4 \pmod 5 \implies \gcd(5, p_{61}-1) = \gcd(5, p_{61}^5-1) = 1$: **$x \mapsto x^5$ (and $x^3$) is a bijection on BOTH $\mathbb{F}_{p_{61}}$ and $\mathbb{F}_{p_{61}^5}$**; $X^5 - \xi$ is always reducible; **$X^5 - X - 5$** reduces via **0 non-scalar muls** (`X^5 = X + 5`) | **Optimal when keeping $p_{61}$ + degree-5/degree-3 Poseidon2**; preserves prime-degree Frobenius HVZK (`5` distinct conjugates, zero intermediate subfields) and zero-grinding `[CDHZ25]` QROM soundness. |
| **2B. Pure-Quintic 61-Bit Primes ($p \equiv 1 \pmod 5$)** | **`p_Sol61 = 2^61 - 2^21 + 1`** (`v2 = 21`, 3-term Solinas) and **`p_R46 = 17665 · 2^46 + 1`** (`v2 = 46`, 4-term Riesel, `p ≡ 5 mod 9`) | Both admit irreducible **$X^5 - 2$** with **4-mul diagonal Frobenius**; `p_R46 = 2^60 + 2^56 + 2^54 + 2^46 + 1` additionally has **full 3-adic cyclotomic inertia** AND **invertible degree-3 $x^3$ Poseidon2 S-box** on $\mathbb{F}_p$ and $\mathbb{F}_{p^5}$! | **`p_R46` is the single cleanest all-in-one 61-bit prime** if pure binomial $X^5 - 2$ + diagonal Frobenius + 3-adic FHE inertia + $x^3$ Poseidon2 are jointly desired; `p_Sol61` is already `bp[2]` in 8-prime `HoistedB61`. |
| **3. Epoch-Folded `Symphony` $\times$ `HoistedB61` (`Dark-GDN`, $16 \times 128 \times 128$)** | High-arity $T$-step Commit-and-Open Ajtai folding over $R_{p_{61}, \Phi_{81}} \cong \mathbb{F}_{p_{61}^{54}}$ (or $R_{p_{61}}$) + **Epoch-Wide Exact `D1b` LogUp** + 1 epoch WHIR + FS-free CP-SNARK | **$T = 64$**: **`4.087 s/step`** (sequential masks) / **`1.117 s/step`** (Rayon masks), **`9.97 KiB/step`**.<br>**$T = 256$**: **`3.959 s/step`** / **`0.989 s/step`**, **`2.49 KiB/step`** (`44.1b` no-wrap margin). | **Modeled only; the prover is not built.** The earlier single-server prototype it is set beside took a *reported* `66.504 s/step`. Approximate range proofs (`Symphony` $\Pi_{\mathrm{rg}}$ alone) **fail `Hole B`** (`[Mechanized]` forgery); epoch-wide exact LogUp closes it with zero slack. |

---

## 1. Power-of-Two / Galois-Ring `vFHE` with 2025–2026 Subrings & Foldable Codes

### 1.1 Gaussian-Period Subrings (`2025/1760` + `2026/927`): Full Decomposition vs Controlled Inertia

Let $m$ be an odd prime conductor, $L = \mathbb{Q}(\zeta_m)$, $\mathcal{O}_L = \mathbb{Z}[\zeta_m]$ of degree $m - 1$, and consider ciphertext modulus $Q = 2^k$ ($k \in \{64, 128\}$), so the relevant rational prime is $r = 2 \nmid m$. Write $f = \mathrm{ord}_m^\times(2)$ and $g = (m - 1)/f$, so $2\mathcal{O}_L = \mathfrak{P}_1 \cdots \mathfrak{P}_g$ splits into $g$ prime ideals of residue field $\mathbb{F}_{2^f}$.

For any subgroup $H \subseteq \mathrm{Gal}(L/\mathbb{Q}) \cong \mathbb{Z}_m^\times$ of order $h \mid (m - 1)$, the fixed subfield $M = L^H = \mathbb{Q}(\eta_0)$ has degree $N_{\mathrm{sub}} = (m - 1)/h$ and ring of integers $\mathcal{O}_M = \mathbb{Z}[\eta_0, \dots, \eta_{N_{\mathrm{sub}}-1}]$ spanned by the normal integral Gaussian-period basis $\eta_i = \sum_{t=0}^{h-1} \zeta_m^{\gamma^{i + t N_{\mathrm{sub}}}}$ ([He et al. `2026/927`, Prop. 4]). By [Peikert–Pepin `2025/1760`, Lemma A.2] and Hensel lifting modulo $2^k$, letting $D = \langle 2 \rangle \subseteq \mathbb{Z}_m^\times$ ($|D| = f$):

$$\mathcal{O}_M / 2^k \mathcal{O}_M \;\cong\; \prod_{i=1}^{g'} \mathrm{GR}(2^k, d), \qquad d = \frac{f}{\gcd(h, f)}, \qquad g' = \frac{N_{\mathrm{sub}}}{d} = \frac{m - 1}{h \cdot d}.$$

Three immediate structural consequences govern `vFHE` parameter selection (all verified in `subring_and_epoch_vfhe_pricing.py` §§1A–1C):

1. **Full Decomposition Subrings ($d = 1$) Re-Create the Lenstra-Constant-2 Trap**:
   In [He et al. `2026/927`], $H$ is chosen to contain the decomposition group $D$ ($f \mid h$, hence $d = 1$) so that plaintext/ciphertext rings split completely into degree-1 slots $\mathcal{O}_M / p^m \mathcal{O}_M \cong (\mathbb{Z}_{p^m})^{N_{\mathrm{sub}}}$ with $O(N_{\mathrm{sub}} \log N_{\mathrm{sub}})$ circulant `Encode`/`Decode` maps (verified on the paper's $q = 13, p^m = 3^2 = 9, N_{\mathrm{sub}} = 2$ construction in Test `1A`). At $p = 2$, however, $d = 1$ yields $\mathcal{O}_M / 2^{64} \mathcal{O}_M \cong (\mathbb{Z}/2^{64}\mathbb{Z})^{N_{\mathrm{sub}}}$. Every prime ideal above $2$ has residue field $\mathbb{F}_2$, so the maximal pairwise-unit-difference (subtractive/exceptional) challenge set in $\mathcal{O}_M / 2^{64}\mathcal{O}_M$ has cardinality **$\min_i |\mathbb{F}_2| = 2$**—the exact obstruction that killed $\mathbb{Z}_{2^{64}}[X]/(X^N + 1)$.
2. **The $m = 65537$ Cyclic 2-Group Trap (`2025/1760`, Remark A.3)**:
   Testing Fermat conductors $m = 257$ ($f = 16, g = 16$, max slot field $\mathbb{F}_{2^{16}}$) and $m = 65537$ ($f = 32, g = 2048$): because $\mathbb{Z}_{65537}^\times \cong C_{65536}$ is a cyclic 2-group, its subgroups $H_a$ of order $2^a$ ($0 \le a \le 16$) are linearly ordered. Whenever $a \le 5$, $H_a \subseteq D$, which shrinks $d = 32 / 2^a$ while leaving $g' = 2048$ untouched ($N_{\mathrm{sub}} = 65536 / 2^a \ge 2048$); whenever $a > 5$, $D \subset H_a$, collapsing $d = 1$ before $g'$ ever drops below $2048$. Thus $m = 65537$ **cannot** produce a dimension-$\sim 4096$ subring with $d > 2$.
3. **Explicit Controlled-Inertia Gaussian-Period Subrings ($d \in \{24, 128, 144\}$)**:
   Choosing $m = h \cdot N_{\mathrm{sub}} + 1$ prime so that $\mathbb{Z}_m^\times \cong C_h \times C_{N_{\mathrm{sub}}}$ (when $\gcd(h, N_{\mathrm{sub}}) = 1$) decouples the slot reduction $|H| = h$ from the 2-adic inertia degree $d$:
   - **Exact Power-of-Two 128-Bit Subring ($N_{\mathrm{sub}} = 4096, d = 128, g' = 32$)**: At **$m = 176,129 = 43 \cdot 4096 + 1$** ($\mathrm{ord}_m(2) = 5504 = 43 \cdot 128$, $|H| = 43$), $\mathcal{O}_M$ has **exact dimension $4096$** and factors modulo $2^{64}$ into $32$ slots of $\mathrm{GR}(2^{64}, 128)$. Each slot has residue field $\mathbb{F}_{2^{128}}$ and exact Lenstra constant **$2^{128}$** (achieved both by binary polynomial lifts $\{\sum_{i=0}^{127} b_i Y^i : b_i \in \{0,1\}\}$ and by the Teichmüller subgroup $\mathcal{T}_{128} \cup \{0\}$).
   - **Medium-Extension Subrings ($d = 24$, 24 bits/challenge)**: Either prime conductor **$m = 3,875,329 = 841 \cdot 4608 + 1$** ($N_{\mathrm{sub}} = 4608 = 192 \times 24$, $\mathrm{GR}(2^{64}, 24)^{192}$) or [Peikert–Pepin `2025/1760`, Lemma A.4] compositum **$C_{241}^{(1)} C_{127}^{(7)}$** of conductor $241 \cdot 127 = 30,607$ ($N_{\mathrm{sub}} = 240 \cdot 18 = 4320 = 180 \times 24$), with $|S| = 2^{24}$ per slot.
   - **1-Shot Soundness-Margin Subring ($N_{\mathrm{sub}} = 4608, d = 144, g' = 32$)**: At **$m = 3,534,337 = 767 \cdot 4608 + 1$**, $\mathcal{O}_M / 2^{64}\mathcal{O}_M \cong \mathrm{GR}(2^{64}, 144)^{32}$, clearing 128-bit sumcheck and proximity-gap round losses in a single challenge ($|S| = 2^{144}$).

### 1.2 Repairing `2025/1767` Foldable Linear Codes in Characteristic $p = 2$

[Wu et al. `2025/1767`] construct $(c, k_0, v)$-foldable linear codes and a BaseFold multilinear PCS over Galois rings $\mathrm{GR}(p^s, d)$ with $O(\log^2 n)$ proof size and verifier work. Inspecting the primary text exposes an immediate characteristic-2 failure—and a clean algebraic repair:

- **The Characteristic-2 Bug (`2025/1767`, Definition 10 & §4.1, p. 8)**: Definition 10 sets the lower-right generator block to $T'_{i-1} = -T_{i-1}$ for $T_{i-1} \leftarrow \mathrm{GR}^\times(p^s, d)$. During `IOPP.Commit` and `IOPP.Query`, linear interpolation divides by $\mathrm{diag}(T_i)[j] - \mathrm{diag}(T'_i)[j] = 2 \cdot \mathrm{diag}(T_i)[j]$. Over $\mathrm{GR}(2^{64}, d)$, $2 \in (2)$ is a **nilpotent zero divisor**, so $2 \cdot \mathrm{diag}(T_i)[j]$ is **never invertible** (as the authors themselves note on p. 8: *"invertible in $\mathrm{GR}(p^s, r)$ if $p \ne 2$"*).
- **Teichmüller Butterfly Repair (Tested End-to-End in Spike `1C`)**: Neither the minimum-distance reduction modulo $p$ (`2025/1767`, Lemma 1, reducing $\mathrm{GR}(2^s, d) \twoheadrightarrow \mathbb{F}_{2^d}$) nor the linear proximity gap (`2025/1767`, Theorems 1–2, proved via Turán's theorem, the Johnson bound, and maximal-ideal coset counting $|(p)| = p^{d(s-1)}$) divides by $2$. For any $d \ge 2$, fix a Teichmüller element $\zeta \in \mathcal{T}_d \setminus \{0, 1\}$ ($\zeta^{2^d - 1} = 1$, $\zeta \not\equiv 1 \pmod 2$) and set:
  $$T'_{i-1} := \zeta \cdot T_{i-1}, \qquad G_i = \begin{pmatrix} G_{i-1} & G_{i-1} \\ G_{i-1} T_{i-1} & G_{i-1} (\zeta T_{i-1}) \end{pmatrix}.$$
  Then $\mathrm{diag}(T_i)[j] - \mathrm{diag}(T'_i)[j] = (1 - \zeta) \mathrm{diag}(T_i)[j] \in \mathrm{GR}^\times(2^{64}, d)$ because $\pi(1 - \zeta) = 1 + \bar{\zeta} \ne 0 \in \mathbb{F}_{2^d}$, and every $2 \times 2$ butterfly modulo $2$ has nonzero determinant $(1 + \bar{\zeta})\bar{t} \ne 0$. Spike `1C` executes `Commit`, `Sumcheck`, `IOPP.Commit`, and `IOPP.Query` end-to-end over $\mathrm{GR}(2^{16}, 4)$ with zero failures.

### 1.3 Exact Pricing & Four Walls: Why We Keep `Riesel p61 + B61Ext5`

We steelman the Galois-ring stack with three simultaneous optimizations: (i) `2025/1767` Remark 2 small-ring commitment encoding over $\mathrm{GR}(2^{64}, d_0)$ ($d_0 = 24$) paired with opening challenges in $\mathrm{GR}(2^{64}, 144)$; (ii) the division-free base-valued prefix sumcheck schedule, keeping witness arrays in $\mathbb{Z}/2^{64}\mathbb{Z}$ for the first $b = 9$ rounds before one $(n/2^b \times 2^b) \times (2^b \times d)$ rectangular matrix product:
$$C_{\mathrm{sc}}(n, d, b) = n \left(\frac{3}{2}\right)^b + 2 d n + 3 m_S(d)\left(\frac{n}{2^b} - 1\right)$$
(verified bit-for-bit in Spike `1C`, reproducing `387.77` `u64` muls/pos at $n = 2^{25}, d = 162, b = 9$ with unbalanced division-free Karatsuba $m_S(162) = 4,323$, and giving `346.8` `u64` muls/pos at $n = 2^{20}, d = 144, b = 9$ with $m_S(144) = 3,663$); and (iii) replacing `2025/1767`'s binary BaseFold with $2^4$-ary WHIR folding.

Even with every optimization granted, four structural walls defeat $\mathbb{Z}_{2^{64}}$ / $\mathrm{GR}(2^{64}, d)$ for `vFHE`:

1. **Wall 1 — `Commit` and Merkle-Committed Intermediate IOPP Oracles Cannot Stay Base-Valued**:
   In sumcheck, intermediate folded tables are prover-private, so prefix folding defers materializing $\mathrm{GR}(2^{64}, d)$ until round $b = 9$. In `2025/1767` `Commit`, however, the diagonal multipliers $T_i \in \mathrm{GR}^\times(2^{64}, d_0)^{c \cdot 2^i}$ vary per codeword index (for minimum distance $\Delta_{C_v}$ over $\mathbb{F}_{2^{d_0}}$), lifting the $4n$-length codeword into dense $\mathrm{GR}(2^{64}, 24)$ (`192 B`/symbol, $m_S(24) = 189$ `u64` muls) across $\log_2 n - 1$ butterfly layers (`7,278.0` `u64` muls/pos vs `88.0` `u64`-eq/pos for `p61` radix-2 NTT—**`82.7×` slower on Commit alone**!). Likewise, `IOPP.Commit` must Merkle-commit the folded codeword $\pi_i$ over $\mathrm{GR}(2^{64}, 144)$ (`1,152 B`/symbol), inflating queried fiber payloads by `16.4×–22.8×`.
2. **Wall 2 — `Hole B` Wraparound on Power-of-Two `ct × ct` Tensor Rescaling (Falsifier in Spike `1C`)**:
   While linear LWR rounding $\lfloor t \langle a, s \rangle / Q \rceil$ commutes with reduction modulo $Q = 2^{64}$, **BFV `ct × ct` tensor rescaling $\lfloor t \cdot (a(X) b(X)) / Q \rceil \bmod Q$ does NOT factor through wrapping `u64` arithmetic**:
   $$\mathrm{round}\!\left(\frac{t(z + k Q)}{Q}\right) = \mathrm{round}\!\left(\frac{t z}{Q}\right) + k t \not\equiv \mathrm{round}\!\left(\frac{t z}{Q}\right) \pmod{Q} \quad (2^{48} \nmid k\text{ at }Q=2^{64}, t=2^{16}).$$
   *Constructive witness (`Spike 1C`)*: At $Q = 2^{64}, t = 2^{16}$, centered operands $a = 2^{33}, b = 2^{32} \in [-Q/2, Q/2)$ have integer product $z = 2^{65}$. Wrapping in `u64` gives $z \bmod 2^{64} = 0 \implies \text{rescaled} = 0$, whereas the true BFV rescaled output is $\lfloor 2^{16} \cdot 2^{65} / 2^{64} \rceil = 2^{17} = 131,072 \not\equiv 0 \pmod{2^{64}}$. Exact `ct × ct` verification at $Q = 2^{64}, t = 2^{16}$ must prove the integer convolution modulo $Q^2 / t = 2^{112}$ (at least $\mathbb{Z}/2^{128}\mathbb{Z}$, `u128` base words) **plus** range checks proving inputs lie in $[-2^{63}, 2^{63})$ and remainders lie in $[0, 2^{48})$—multiplying all `u64` op counts by `3×` and proof bytes by `2×`!
3. **Wall 3 — Absence of Native Radix-2 NTT & Depth-1 FHE Ceiling at $Q = 2^{64}$**:
   $(\mathbb{Z}/2^{64}\mathbb{Z})^\times \cong C_2 \times C_{2^{62}}$ has no odd-order or large 2-power roots of unity with invertible differences, precluding radix-2 NTTs without lifting to three ~50-bit primes (re-importing RNS cross-limb obligations). Moreover, at $Q = 2^{64}, t \in \{2^{16}, 2^{20}\}$, noise growth restricts BFV to multiplicative depth 1.
4. **Wall 4 — T-Function Collapse of Polynomial Hashes**:
   Every polynomial map $F$ over $\mathbb{Z}/2^k\mathbb{Z}$ or $\mathrm{GR}(2^k, d)$ satisfies $x \equiv y \pmod 2 \implies F(x) \equiv F(y) \pmod 2$, reducing preimage inversion to one $\mathbb{F}_{2^d}$ solve plus $k - 1$ Hensel linear solves (`63/64` of the state bits buy zero algebraic hash security).

#### Concrete Prover Cost & Proof Size Comparison ($n = 2^{20}$, 128-Bit Soundness, Blowup $c = 4$)

| Substrate & PCS Configuration | Commit (`u64` muls/$n$) | Prefix Sumcheck (`u64` muls/$n$) | IOPP Fold (`u64` muls/$n$) | Total (`u64` muls/$n$) | Prover Ratio vs `p61` | Proof Size (KiB) | Size Ratio vs `p61` |
|---|---:|---:|---:|---:|---:|---:|---:|
| **`Riesel p61 + B61Ext5` (`2^4`-ary Coset-NTT WHIR, conservative `2 u64/fmul`)** | **`88.0`** | **`38.0`** | **`55.0`** | **`181.0`** | **`1.00×`** | **`310.4`** | **`1.00×`** |
| `GR(2^64, 24) -> GR(2^64, 144)` (`2025/1767` Binary BaseFold + Prefix $b=9$) | `7,278.0` | `346.8` | `20,898.0` | `28,522.8` | `157.58×` | `6,595.5` | `21.25×` |
| `GR(2^64, 24) -> GR(2^64, 144)` (Steelmanned `2^4`-ary WHIR + Prefix $b=9$) | `7,278.0` | `346.8` | `4,059.0` | `11,683.8` | `64.55×` | `5,091.7` | `16.41×` |
| `GR(2^64, 144)` 1-Shot (`2025/1767` Binary BaseFold + Prefix $b=9$) | `132,930.0` | `346.8` | `20,898.0` | `154,174.8` | `851.79×` | `7,075.5` | `22.80×` |
| `GR(2^128, 24) -> GR(2^128, 144)` (`Hole B` `ct × ct` Sound `u128`, `2^4`-ary WHIR) | `21,834.0` | `1,040.5` | `12,177.0` | `35,051.5` | `193.65×` | `10,064.2` | `32.43×` |

> [!IMPORTANT]
> **Result on Question 1** (`[Modeled]`): Even after repairing `2025/1767` for characteristic $2$, deploying `2025/1760` + `2026/927` Gaussian-period subrings to shrink the commitment ring to $\mathrm{GR}(2^{64}, 24)$, applying division-free base-valued prefix folding ($b = 9$), and upgrading BaseFold to $2^4$-ary WHIR, **the Galois-ring stack remains `64.6×` slower (`193.7×` when `ct × ct` `Hole B` soundness is enforced via `u128`) and `16.4×–32.4×` larger in proof bytes than `Riesel p61 + B61Ext5`.** The sole regime where $\mathbb{Z}_{2^{64}}$ + Gaussian-period subrings wins is **non-LDE VOLE-ZK / RMFE over linear LWR (`ct × pt` only)**, where neither BaseFold encoding nor `ct × ct` integer rescaling appears.

---

## 2. Quintic Extensions (`B61Ext5`) over 61-Bit Primes: The S-Box / Binomial Dichotomy

### 2.1 The Mod-5 Dichotomy Theorem (`Spike 2A`)

To clear `[CDHZ25]` multi-round QROM soundness against $Q_{\mathrm{qrom}} = 2^{64}$ quantum oracle queries without proof-of-work grinding, round-by-round error must stay below $2^{-264.5}$ (per `[CDHZ25]`). For 61-bit primes ($p \approx 2^{61}$), quartic extensions ($|\mathbb{F}_{p^4}| < 2^{244}$) fall $> 20$ bits short, whereas **quintic extensions** ($|E| = p^5 \approx 2^{304.94} \gg 2^{264.5}$) clear the QROM bar with $> 34$ bits of algebraic round slack and **zero proper intermediate subfields** (since $[E : \mathbb{F}_p] = 5$ is prime).

However, a classic Fermat identity creates a hard dichotomy between **pure binomial irreducibility** ($X^5 - \xi$) and **degree-5 Poseidon2 S-box invertibility** ($x \mapsto x^5$):

**Proposition 2.1 (Quintic S-Box vs Pure Binomial Dichotomy).** *For every prime $p \ne 5$:*
1. $\gcd(5, p - 1) = 1 \iff \gcd(5, p^5 - 1) = 1$. *(Proof: By Fermat's Little Theorem, $p^5 \equiv p \pmod 5$, so $5 \mid (p^5 - 1) \iff p^5 \equiv 1 \pmod 5 \iff p \equiv 1 \pmod 5 \iff 5 \mid (p - 1)$.)*
2. **Regime B ($p \not\equiv 1 \pmod 5$, i.e. $p \equiv 2, 3, 4 \pmod 5$)**:
   - $x \mapsto x^5$ is an invertible permutation on **both** the base field $\mathbb{F}_p$ and the entire quintic extension $\mathbb{F}_{p^5}$.
   - **No pure binomial $X^5 - \xi$ ($\xi \in \mathbb{F}_p$) is irreducible over $\mathbb{F}_p$**, because $x \mapsto x^5$ is surjective on $\mathbb{F}_p$, giving $X^5 - \xi$ the explicit base-field linear factor $(X - \xi^{d_{\mathrm{inv}, 1}})$.
3. **Regime A ($p \equiv 1 \pmod 5$)**:
   - $X^5 - \xi$ is irreducible over $\mathbb{F}_p$ whenever $\xi^{(p-1)/5} \ne 1$ (Serret's criterion), and Frobenius acts diagonally via $\sigma(\sum_{i=0}^4 c_i X^i) = \sum_{i=0}^4 c_i \zeta_5^i X^i$ (`4` base-field multiplications).
   - $5 \mid (p - 1)$ and $5 \mid (p^5 - 1)$, so **$x \mapsto x^5$ is a 5-to-1 non-permutation on both $\mathbb{F}_p^\times$ and $\mathbb{F}_{p^5}^\times$**; Poseidon2 must use $x^3$ (iff $p \equiv 2 \pmod 3$, since $2^5 - 1 = 31 \equiv 1 \pmod 3 \implies \gcd(3, p^5 - 1) = 1$!) or $x^7$ (when $p \equiv 1 \pmod 3$ and $p \not\equiv 1 \pmod 7$).

### 2.2 `B61Ext5` over Riesel $p_{61} = 2^{61} - 2^{54} + 1 = 127 \cdot 2^{54} + 1$

Checking $p_{61} = 2,287,828,610,704,211,969$ modulo $5$ and $9$ (`Spike 2A`):
- $2^{61} = (2^4)^{15} \cdot 2^1 \equiv 2 \pmod 5$ and $2^{54} = (2^4)^{13} \cdot 2^2 \equiv 4 \pmod 5$, so:
  $$p_{61} = 2^{61} - 2^{54} + 1 \equiv 2 - 4 + 1 = -1 \equiv \mathbf{4 \pmod 5}, \qquad p_{61}^5 - 1 \equiv (-1)^5 - 1 \equiv \mathbf{3 \pmod 5}.$$
  *(Note: $2^{54} \equiv 4 \pmod 5$ rather than $1 \pmod 5$, yielding $p_{61} \equiv 4 \pmod 5$ rather than $2 \pmod 5$; in both cases $\gcd(5, p_{61} - 1) = \gcd(5, p_{61}^5 - 1) = 1$!)*
- $p_{61} \equiv \mathbf{2 \pmod 9}$, so $\gcd(3, p_{61} - 1) = \gcd(3, p_{61}^5 - 1) = 1$ **and** $\mathrm{ord}_{3^{k+1}}(p_{61}) = 2 \cdot 3^k$ (full 3-adic cyclotomic inertia!).
- Every $\xi \in \mathbb{F}_{p_{61}}$ has the explicit 5th root $\xi^{(3 p_{61} - 2)/5} \in \mathbb{F}_{p_{61}}$, so $X^5 - \xi$ always splits into $(X - r)$ times two irreducible quadratics.
- Searching ultra-sparse trinomials $P(X) = X^5 - X - b$ ($X^5 \equiv X + b$, fixing the linear coefficient to $+1$ so it requires **zero multiplications**!) yields the minimal irreducible trinomial:
  $$B61\text{Ext}5 := \mathbb{F}_{p_{61}}[X] / (X^5 - X - 5), \qquad |B61\text{Ext}5| = p_{61}^5 \approx 2^{304.943}.$$

**Why $X^5 - X - 5$ Pays Zero Extra Multiplication Penalty Over $X^5 - \xi$:**
Given degree-4 operands $u(X), v(X)$ with unreduced degree-8 product $t_0 + t_1 X + \dots + t_8 X^8$ (`15` base-field multiplications via division-free Karatsuba, or `9` Beaver triples in collaborative MPC via 9-point Toom-3 evaluation at $\{0, \pm 1, \pm 2, \pm 3, 4, \infty\}$), modular reduction uses $X^{5+k} \equiv X^{1+k} + 5 X^k$ ($0 \le k \le 3$):
$$r_0 = t_0 + 5 t_5, \quad r_1 = t_1 + t_5 + 5 t_6, \quad r_2 = t_2 + t_6 + 5 t_7, \quad r_3 = t_3 + t_7 + 5 t_8, \quad r_4 = t_4 + t_8.$$
Multiplying by $5 = 4 + 1$ is one left-shift-by-2 plus one add (`(x << 2) + x`), costing **0 hardware `mul` instructions** and just 4 extra `u64` additions relative to $X^5 - 3$. Meanwhile:
- **Frobenius $\sigma(u) = u^{p_{61}}$**: Linear over $\mathbb{F}_{p_{61}}$ with precomputed $5 \times 5$ matrix $M_\sigma$ (`col 0 = (1,0,0,0,0)`), executing in **5 lazy `u128` 4-term dot products** (`5` `red128` folds vs `4` for diagonal Frobenius—only evaluated on OOD/HVZK verifier steps, never inside the $O(n)$ sumcheck inner loop!).
- **Itoh–Tsujii Inversion**: $u^{-1} = N(u)^{-1} \cdot \prod_{i=1}^4 \sigma^i(u)$ where $N(u) \in \mathbb{F}_{p_{61}}^\times$ costs `4` Frobenius maps + `4` `Ext5` products + `1` base-field inversion.
- **HVZK Frobenius CRT Blinding** (the CRT-blinding lemmas of our earlier quintic-extension write-up, not in this repository): Holds verbatim because $[B61\text{Ext}5 : \mathbb{F}_{p_{61}}] = 5$ is prime, so every $z \in B61\text{Ext}5 \setminus \mathbb{F}_{p_{61}}$ has 5 distinct conjugates $\{\sigma^i(z)\}_{i=0}^4$ (`Spike 2A`).

### 2.3 Head-to-Head Against 61-Bit Pure-Quintic Primes ($p \equiv 1 \pmod 5$)

`Spike 2A` systematically searches Solinas, Riesel, and Crandall 61-bit primes satisfying $p \equiv 1 \pmod 5$:

| Prime Candidate | Exact Form | $v_2(p-1)$ | $p \bmod 9$ (3-Adic Inert?) | Irreducible Quintic | Frobenius Cost | Min Invertible Poseidon2 S-Box on $\mathbb{F}_p$ & $\mathbb{F}_{p^5}$ |
|---|---|---:|---|---|---|
| **`p61` (Riesel baseline)** | $2^{61} - 2^{54} + 1 = 127 \cdot 2^{54} + 1$ | **`54`** | `2` (**Yes**, $\Phi_{3^k}$ inert) | $X^5 - X - 5$ (trinomial) | `5` lazy `u128` dots | **$x^3$ (2 muls) and $x^5$ (3 muls)** |
| **`p_R46_inert3` (New Riesel Winner)** | $2^{60} + 2^{56} + 2^{54} + 2^{46} + 1 = 17665 \cdot 2^{46} + 1$ | **`46`** | `5` (**Yes**, $\Phi_{3^k}$ inert) | **$X^5 - 2$ (pure binomial)** | **`4` base muls (diagonal)** | **$x^3$ (2 muls; $p \equiv 2 \bmod 3$!)** |
| **`p_R55` (Max 2-Adicity Pure-Quintic)** | $2^{60} + 2^{56} + 2^{55} + 1 = 35 \cdot 2^{55} + 1$ | **`55`** | `8` (No; 2-split) | **$X^5 - 2$ (pure binomial)** | **`4` base muls (diagonal)** | **$x^3$ (2 muls; $p \equiv 2 \bmod 3$!)** |
| **`p_Sol61` (3-Term Solinas, `bp[2]`)** | $2^{61} - 2^{21} + 1$ | `21` | `4` (No; deg-$3^{k-1}$) | **$X^5 - 2$ (pure binomial)** | **`4` base muls (diagonal)** | $x^7$ (`4` muls; $3, 5 \mid p-1$) |
| **`q0_HoistedB61` (Deployed `qp[0]`)** | $2^{61} - 376,831 = 2^{61} - 23 \cdot 2^{14} + 1$ | `14` | `1` (No) | **$X^5 - 3$ (pure binomial)** | **`4` base muls (diagonal)** | $x^7$ (`4` muls; $3, 5 \mid p-1$) |
| **`p_Crandall_inert3` (2-Fold Crandall)** | $2^{61} - 4,636,671$ ($\delta < 2^{23} < 2^{27}$) | `14` | `5` (**Yes**, $\Phi_{3^k}$ inert) | **$X^5 - 2$ (pure binomial)** | **`4` base muls (diagonal)** | **$x^3$ (2 muls)** |

> [!TIP]
> **Two upgrades for the prover to build**:
> 1. In the deployed 8-prime `HoistedB61` RNS basis, `qp[0] = 2^61 - 376,831` and `bp[2] = 2^61 - 2^21 + 1` **already satisfy $p \equiv 1 \pmod 5$**! Upgrading `WhirPcs61` from cubic `Ext3` (`~183` bits, insufficient for 128-bit `[CDHZ25]` QROM without grinding) to pure-quintic **`Fp5 = GF(qp[0])[X]/(X^5 - 3)`** (`~305` bits) is the extension field the prover should use for that prime, with diagonal 4-mul Frobenius.
> 2. For greenfield single-prime / 3-adic-inert designs, **`p_R46_inert3 = 2^60 + 2^56 + 2^54 + 2^46 + 1`** achieves *simultaneously*: 46-bit 2-adicity, 4-term shift-add reduction, pure-quintic $X^5 - 2$ irreducibility, 4-mul diagonal Frobenius, full 3-adic cyclotomic inertia ($p \equiv 5 \pmod 9$), and a **degree-3 $x^3$ Poseidon2 S-box** across both $\mathbb{F}_p$ and $\mathbb{F}_{p^5}$! Meanwhile, keeping **`p61 = 2^61 - 2^54 + 1`** with trinomial **`X^5 - X - 5`** pays zero extra `Ext5` multiplication cost and supports both $x^3$ and $x^5$ S-boxes.

---

## 3. Epoch-Folded `vFHE` (`Symphony 2025/1905` $\times$ `HoistedB61`)

### 3.1 How `Symphony` (`2025/1905`) Folds $K = 2^6 \dots 2^{12}$ Instances Without FS Hash Circuits

Prior folding-based IVC schemes (Nova, LatticeFold, Mangrove) recursively verify step $\ell$'s folding verifier—including its Fiat–Shamir random oracle hashes—inside step $\ell + 1$'s R1CS circuit, creating both a massive proving bottleneck (thousands of hash gates per step) and heuristic ROM-instantiation circularity (`[KRS25]`).

Binyi Chen's **Symphony** ([`2025/1905`], §§3–6) eliminates recursive verifier circuits altogether via two mechanisms:

1. **Single-Shot High-Arity Tensor-of-Rings Folding ($\Pi_{\mathrm{fold}}$, `2025/1905` Fig. 4)**:
   - Over $R_q = \mathbb{Z}_q[X]/(f_{\mathrm{ring}}(X))$ (rank $d_R$), challenge field $K = \mathbb{F}_{q^5}$, and tensor module $E = K \otimes_{\mathbb{F}_q} R_q \cong \mathbb{Z}_q^{5 \times d_R}$, the prover streams $\ell_{\mathrm{np}} = T$ step witnesses $f^{(1)}, \dots, f^{(T)} \in R_q^n$ and emits Module-SIS Ajtai commitments $c_\ell = A f^{(\ell)} \in R_q^\kappa$.
   - Instead of $\ell_{\mathrm{np}}$ sumchecks and $\ell_{\mathrm{np}}$ PCS openings, all $T$ R1CS/polynomial claims and monomial range-check claims are batched with powers of $\alpha \leftarrow K$ into **just two shared degree-3 sumchecks** of size $m, n$ (independent of $T$!), then folded in one shot via $\beta \leftarrow S^T \subset R_q^T$:
     $$f^* = \sum_{\ell=1}^T \beta_\ell f^{(\ell)}, \qquad c^* = \sum_{\ell=1}^T \beta_\ell c_\ell, \qquad v^* = \sum_{\ell=1}^T \beta_\ell v_\ell \in E^4.$$
   - *(Contrast with `ProtogaLattice` [`2026/1317`])*: `ProtogaLattice` avoids sumcheck via Gröbner reduction modulo $I = \langle Y_i Y_j - Y_i \rangle_{j \le i}$, which incurs $\binom{k+1}{2} = O(k^2)$ cross-term commitments (restricting practical arity to $k \in \{1, 2\}$ plus heavy $O(n)$ witness-bootstrapping splits) and still requires $O(\log n)$-round black-box range proofs. For streaming $T \in \{64, 256\}$ uniform `vFHE` steps, `Symphony`'s $O(T \cdot n)$ linear-in-$T$ high-arity sumcheck batching strictly dominates.
2. **Commit-and-Open ROM SNARK Compiler (`2025/1905` Construction 6.1, Zero In-Circuit Hashes)**:
   - In each of the $\mathrm{rnd} = O(\log n)$ interactive rounds of $\Pi_{\mathrm{fold}}$, the prover commits to round message $m_i$ using a straightline-extractable outer Merkle/WHIR commitment $c_{\mathrm{fs}, i} = \Pi_{\mathrm{cm}}.\mathrm{Commit}(m_i)$ (`32–50 B`) and derives $r_{i+1} = H(\mathrm{tr}, c_{\mathrm{fs}, i})$ **outside any circuit**.
   - At epoch end, the **verifier** recomputes all challenges $(r_1, \dots, r_{\mathrm{rnd}+1})$ directly from $(c_{\mathrm{fs}, i})_{i=0}^{\mathrm{rnd}}$ in $< 1\text{ ms}$ on the host CPU.
   - The prover emits (i) a tiny CP-SNARK $\pi_{\mathrm{cp}}$ proving $(m_i)$ open $(c_{\mathrm{fs}, i})$ and satisfy the **purely algebraic** folding transition $x_o = f_{\mathrm{alg}}(x, (m_i), (r_i))$ ($\sim 2^{16}\text{–}2^{17}$ $R_q$-scalar muls, **0 hash gates, 0 Merkle gates**), and (ii) **one** PCS opening proof $\pi_{\mathrm{snark}}$ (`WhirPcs61`) for the single folded linear witness $f^*$!

### 3.2 Two Theorems Closing the `p61` + `HoistedB61` Soundness Seams

Porting `Symphony` onto native 61-bit Riesel/Crandall primes (`p61`) and the earlier prototype's hoisted rescale certificate (`HoistedRescaleCert`) exposes two traps, both closed constructively and checked in `Spikes 3A & 3B`:

#### Seam A: Full Splitting of $X^{64} + 1 \bmod p_{61}$ vs `[LS18]` Invertible Differences

`Symphony` §2.1 relies on `[LS18, Cor. 1.2]` (requiring $X^{64}+1$ to split into only 2 irreducible factors mod $q$, i.e. $q \equiv 3, 5 \pmod 8$) so that ternary/quintary challenges $S - S \setminus \{0\}$ are invertible in $R_q$. Over high-2-adicity NTT primes like $p_{61} = 127 \cdot 2^{54} + 1$ (or `p_R46`), $X^{64} + 1$ **splits completely into 64 linear factors**, so dense ternary differences vanish on roots of unity whenever $p_{61} \mid \mathrm{Res}(s_1 - s_2, X^{64}+1)$.

We have two clean ways around this:
1. **Signed-Monomial Challenge Repetition over $R_{p_{61}} = \mathbb{Z}_{p_{61}}[X]/(X^{64}+1)$**: Every root $\zeta$ of $X^{64}+1 \equiv 0 \pmod{p_{61}}$ has order $128$, so for $S_{\mathrm{mon}} = \{0\} \cup \{\pm X^j : 0 \le j < 64\}$ ($|S_{\mathrm{mon}}| = 129$, $\|S_{\mathrm{mon}}\|_{\mathrm{op}} = 1$), every distinct difference $\pm X^a \mp X^b$ is **unconditionally invertible** in $R_{p_{61}}$, and $A f^{(\ell)}$ enjoys fast radix-2 NTTs (folding $T \to 20$ vectors with $c_{\mathrm{rep}} = 20$ challenges, or $T \to 10$ over $X^{8192}+1$).
2. **Exact 1-Shot Field Folding over Inert 3-Power Cyclotomic $\Phi_{81}(X) = X^{54} + X^{27} + 1$ (`Theorem 3.1`; irreducibility `[Simulated]` in `Spike 3A`, the lookup `[Mechanized]` `phi81_monomial_constant_term_lookup`)**:
   Because $p_{61} \equiv 2 \pmod 9$ (and `p_R46` $\equiv 5 \pmod 9$, `qp[2]` $\equiv 2 \pmod 9$), $\Phi_{81}(X) = X^{54} + X^{27} + 1$ is **irreducible** over $\mathbb{F}_{p_{61}}$, making $R_{p_{61}, \Phi_{81}} \cong \mathbb{F}_{p_{61}^{54}}$ **a field**! Every nonzero difference $s_1 - s_2 \in S - S \setminus \{0\}$ is a unit with **zero norm restriction** ($S = \{-3,\dots,3\}^{54}$ gives $|S| = 7^{54} \approx 2^{151.6}$ in 1 shot!). Moreover, we prove the exact 3-power port of `LatticeFold+` / `Symphony` Lemma 2.1:

**Theorem 3.1 (Exact Monomial Table Lookup over $\Phi_{3^{k+1}}$).** *Let $m = 3^k$ ($m = 27, d_R = 2m = 54$ for $\Phi_{81}$), $\mathcal{M} = \{0, 1, X, \dots, X^{2m-1}\} \subset R_{q, \Phi_{3^{k+1}}}$ (characterized without change by `Symphony` Lemma A.1: $\mathrm{ev}_b(\beta)^2 = \mathrm{ev}_b(\beta^2)$ over $K[X]$), and define:*
$$t_\Phi(X) := -\sum_{i=1}^{m-1} i \cdot X^{2m - i} \in \mathbb{Z}_q[X] / (X^{2m} + X^m + 1).$$
*Then for every $b \in \mathcal{M}$, $\mathrm{ct}(b \cdot t_\Phi(X)) \in (-m, m) = [-(m-1), m-1]$:*
- $\mathrm{ct}(0 \cdot t_\Phi) = \mathrm{ct}(1 \cdot t_\Phi) = \mathrm{ct}(X^m \cdot t_\Phi) = 0$;
- *For $1 \le i < m$: $\mathrm{ct}(X^i \cdot t_\Phi(X)) = +i$ (via $X^{2m} = -X^m - 1 \implies \mathrm{ct}(X^{2m}) = -1$), and $\mathrm{ct}(X^{m+i} \cdot t_\Phi(X)) = -i$ (via $X^{3m} = +1 \implies \mathrm{ct}(X^{3m}) = +1$).*
*Hence $\mathrm{Exp}_\Phi(0) = 0$, $\mathrm{Exp}_\Phi(+i) = X^i$, $\mathrm{Exp}_\Phi(-i) = X^{m+i}$ gives an exact zero-slack lookup on $(-m, m)$.*

#### Seam B: Odd-$Q$ Symmetric Cancellation & Why Approximate $\Pi_{\mathrm{rg}}$ Alone Breaks `Hole B` (`Spike 3B`)

First, because the RNS ciphertext modulus $Q = q_0 q_1 q_2$ is **odd**, $Q - 1 = 2 \lfloor Q/2 \rfloor$ is even, so the Euclidean remainder interval $s_j \in [0, Q - 1]$ is symmetric around $\lfloor Q/2 \rfloor$: setting $\tilde{s}_j := s_j - \lfloor Q/2 \rfloor \in [-\lfloor Q/2 \rfloor, +\lfloor Q/2 \rfloor]$ cancels $+\lfloor Q/2 \rfloor \sum_{j<N} X^j$ from both sides of the hoisted rescale certificate:
$$t \cdot P_{\mathrm{sum}}^{(\ell)}(X) = Q \cdot y^{(\ell)}(X) + \tilde{s}^{(\ell)}(X) + t \cdot (X^N + 1) \cdot K_{\mathrm{quot}}^{(\ell)}(X), \qquad \|\tilde{s}^{(\ell)}\|_\infty \le \lfloor Q/2 \rfloor.$$

> [!WARNING]
> **Soundness catch (`Falsifier E-ApproxSlack` in `Spike 3B`; `[Mechanized]` `symphony_approx_slack_forgery`)**:
> `Symphony`'s random-projection range proof $\Pi_{\mathrm{rg}}$ (`2025/1905` Theorem 3.1) is **approximate**: for honest base-$2^w$ digits $|d_m| < 2^w$, extraction only guarantees $\|F_{i,j}\|_2 \le B' = \frac{16}{\sqrt{30}} B_{d_R, k_g} \approx 27.7 \sqrt{\ell_h} \cdot 2^{w-1} \gg 2^w$. If $\Pi_{\mathrm{rg}}$ alone guards the digits of $\tilde{s}^{(\ell)}$, a cheating prover can forge $y_{\mathrm{forge}} = y_{\mathrm{true}} - 1$ and $\tilde{s}_{\mathrm{forge}} = \tilde{s}_{\mathrm{true}} + Q$ by absorbing $+Q$ into slack digits $|d'_m| \le B'$ (`Spike 3B` constructively exhibits this forgery passing approximate-only verification!).
>
> **Exact Closure (Epoch-Wide Aggregated Multiplicity `D1b` LogUp + Ajtai Folding)**:
> Every step $\ell \in [1, T]$ decomposes inputs and $\tilde{s}^{(\ell)} + \lfloor Q/2 \rfloor$ via zero-slack **`Exact-Garner-15`** (`w = 20`-bit digits in $[0, 2^{20})$) and accumulates all digit occurrences across the entire $T$-step epoch into **one shared multiplicity table `mult_epoch[0 .. 2^20)`** (`2^20` entries independent of $T$!). The LogUp rational sumcheck $\sum_{\ell, j} \frac{1}{\alpha - d_{\ell, j}} = \sum_{v < 2^{20}} \frac{\mathrm{mult}_{\mathrm{epoch}}[v]}{\alpha - v}$ batches directly into `Symphony`'s shared `B61Ext5` sumcheck, enforcing **exact** $0 \le s_j < Q$ on every step $\ell \in [1, T]$ while `Symphony` folds all $T$ witnesses into **one** epoch-end `WhirPcs61` opening!

### 3.3 Epoch-Folded `Dark-GDN` Protocol and Its Cost Model `[Modeled]`

#### Where the Earlier Prototype's `66.504 s/step` Went (`dark_gdn_continual`, Apple M2 Max, 8 Rayon Threads, *reported*)

This is our own earlier single-server prototype (threshold BFV, per-step state proofs). Its run is not archived and is not in this repository, so the phase times are *reported*; they are what the model below starts from.

On the full `Qwen3.5-0.8B` fast-weight geometry (`16` heads $\times 128 \times 128 = 262,144$ weights in `32` `B61` $N = 8192$ ciphertexts), one steady-state adaptation step (`Adapt Ep1`, $\tau = 1$ with depth-1 refresh) takes **`66,504.11 ms`**:

| Prototype Phase (`Adapt Ep1`, $\tau = 1$) | Reported ms | Root Bottleneck Identified in Source | Epoch-Folded Resolution ($T \in \{64, 256\}$) |
|---|---:|---|---|
| 1. `refresh_depth1_state_if_needed` | `28,696.89` (`43.2%`) | Runs after *every* $\tau=1$ step: `32` `e2s_ct3` crossings (`96` eager `SuccinctPcs` LDE+Merkle proofs!) + `32` `s2e` + RNS precompute | Division-free Neumann WY identity `(I + L)^{-1} (V - K S_0^T)` keeps `S_0` at **depth 1 across the entire $T$-step epoch**: refresh runs **once per $T$ steps**, and its `96` `R_PD` proofs fold into the epoch! |
| 2. `spdz_wy_cross_ms` | `29,894.17` (`45.0%`) | Scales linearly even at $\tau = 2$ (`64.33 s`) because `32 τ` `e2s_ct3` reads run **`96 τ` eager `SuccinctPcs` LDE+Merkle proofs** (`~26.40 s/step`) + `240` single-threaded RLWE mask encryptions (`~3.49 s/step`) | Replace per-step `96` `SuccinctPcs` LDE openings of $R_{\mathrm{PD}}$ with **streaming Ajtai commit + Symphony folding** (`~0.18 s`), leaving only raw RNS-NTT crossing (`3.49 s` seq. / `0.52 s` 16-head Rayon)! |
| 3. `whir_prove_ms` + `whir_vfy_ms` | `6,842.69` (`10.3%`) | Full 32-ciphertext `WhirPcs61 + MonolithicC4 LogUp` state opening emitted **every step** (`478.1 KiB/step`) | Emitted **once per $T$-step epoch** alongside the single folded witness `WhirPcs61` + FS-free CP-SNARK $\pi_{\mathrm{cp}}$ (`~8.79 s / T`)! |
| 4. `read_prove` + `adapt_prove` + `cert_vfy` | `1,070.36` (`1.6%`) | Un-succinct `HoistedWitness` (`+40.12 s/step` if eager succinct `prove_hoisted_whir` is enabled across all 16 heads -> **`106.62 s/step`**!) | `decay` (`16` heads) and hoisted rank-$T$ `delta` BEHZ rescale/relin (`16` heads) run **once per epoch** (`0.62 s / T`); per-step work is pure RNS-NTT read/outer accumulate (`0.14 s`) + streaming Ajtai/sumcheck (`0.28 s`)! |

#### Cost Model Across Epoch Sizes $T \in \{1, 64, 256\}$ (`Spike 3C`, `[Modeled]`)

```mermaid
flowchart LR
    subgraph Stream["Streaming Per-Step Loop (l = 1 .. T, O(n) RAM)"]
        S1["RNS-NTT Read S_0 * k_l + Raw E2S/S2E Crossing (0 LDEs)"] --> S2["Ajtai Commit c_l = A f^(l) + Update mult_epoch[0..2^20)"]
        S2 --> S3["Accumulate Outer Digest c_{fs,l} (Outside Circuit)"]
    end
    subgraph EpochEnd["Once Per T-Step Epoch (~11.3 s Total)"]
        E1["2 Batched B61Ext5 Sumchecks (Rescale + Garner + Epoch LogUp + R_PD)"] --> E2["1-Shot Fold f* = sum beta_l f^(l) (||f*||_inf <= 61,440 << p61/2)"]
        E2 --> E3["1 Hoisted WY Delta Rescale + 1 Depth-1 Refresh"]
        E3 --> E4["1 WhirPcs61 Opening on f* & S_T + 1 FS-Free CP-SNARK pi_cp"]
    end
    Stream --> EpochEnd
```

| Configuration (`[Modeled]` unless marked) | Epoch $T$ | Worst $\|f^*\|_\infty$ | Spare Bits Below $p_{61}/2$ | $\log_2 \beta_{\mathrm{SIS}}$ ($\kappa=14$, $>128$b PQ) | WY-Only (`s/step`) | **Symphony (Seq. Mask `s/step`)** | **Symphony + 16-Head Rayon (`s/step`)** | Amortized Proof (`KiB/step`) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Earlier prototype `dark_gdn_continual` (eager state WHIR, un-succinct compute), *reported* | `1` | — | — | — | `66.504` | — | — | `478.13` |
| Eager Full-Succinct (`+ 16`-head `HoistedWhir`) | `1` | — | — | — | `106.624` | — | — | `7,319.80` |
| **Epoch-Folded `Symphony × HoistedB61`** | **`1`** | `240` | `52.08 b` | `27.64 b` | `66.660` | **`15.173`** | **`12.203`** | `638.00` |
| **Epoch-Folded `Symphony × HoistedB61`** | **`64`** | `15,360` | `46.08 b` | `33.64 b` | `31.067` | **`4.087`** | **`1.117`** | **`9.97`** |
| **Epoch-Folded `Symphony × HoistedB61`** | **`256`** | `61,440` | `44.08 b` | `35.64 b` | `30.647` | **`3.959`** | **`0.989`** | **`2.49`** |

> [!NOTE]
> **Why WY chunking alone plateaus near `30.6 s/step` in the model while `Symphony × HoistedB61` reaches `0.99–1.12 s/step`**:
> In the `WY-Only` column, amortizing the depth-1 state refresh (`28.70 s` reported in the prototype) and the terminal state `WHIR` (`6.84 s`) across $T = 64..256$ steps leaves `~30.6 s/step`, because `spdz_wy_cross_ms` (`29.89 s/step`) runs `96` eager Reed–Solomon `SuccinctPcs` proofs per step inside `e2s_ct3`. Folding those `96` per-step $R_{\mathrm{PD}}$ proofs and all `HoistedB61` rescale witnesses via `Symphony` + epoch-wide exact LogUp removes every per-step LDE/Merkle tree in the model (`~4.0 s/step` with sequential masks, `0.99–1.12 s/step` once the 16 independent per-head RLWE mask encryptions run under `rayon`), while moving compute soundness from custodian-checked witnesses to public succinct ZK at `2.49–9.97 KiB/step`. These are model outputs from the prototype's reported phase times; the built prover's figures replace them.
>
> The prototype's per-step crossing floor (`32` full-ring decryptions, `240` mask encryptions) is what the TM-HSS crossing removes; the joint model is in [`crosspollinated-dark-matrix-hss-vfhe.md`](./crosspollinated-dark-matrix-hss-vfhe.md) §3.

---

## Primary References

- **[Peikert–Pepin `2025/1760`]** Chris Peikert and Zachary Pepin, *Vive Galois! Part 1: Optimal SIMD Packing and Packed Bootstrapping for FHE*, IACR ePrint 2025/1760 (Sep 2025).
- **[Wu et al. `2025/1767`]** Zhuo Wu, Xinxuan Zhang, Yi Deng, Yuanju Wei, Zhongliang Zhang, and Liuyu Yang, *Polylogarithmic Polynomial Commitment Scheme over Galois Rings*, IACR ePrint 2025/1767 (2025).
- **[Chen `2025/1905`]** Binyi Chen, *Symphony: Scalable SNARKs in the Random Oracle Model from Lattice-Based High-Arity Folding*, IACR ePrint 2025/1905 (rev. 2026).
- **[He et al. `2026/927`]** Yimeng He, San Ling, Yimin Shi, Benjamin Hong Meng Tan, Huaxiong Wang, and Allen Siwei Yang, *Fully Homomorphic Encryption on the Ring of Gaussian Periods*, IACR ePrint 2026/927 (May 2026).
- **[Balbás–Nitulescu–Plançon `2026/1317`]** David Balbás, Anca Nitulescu, and Maxime Plançon, *ProtogaLattice: Constant-Round Lattice-based Folding for General Polynomial Relations*, IACR ePrint 2026/1317 (2026).
- **[CDHZ25 / CWYZ26 / DKT26]** Multi-round QROM state-restoration (`CDHZ25`), affine WHIR (`CWYZ26`), and Johnson-radius characteristic-free mutual correlated agreement (`DKT26`, Theorem 5.12).
