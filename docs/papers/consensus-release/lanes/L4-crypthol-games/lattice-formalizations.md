# Lattice assumptions of C1 and TSKE: who has formalized what, and what we should do

21 December 2026. Research lane for ember's question: are the lattice facts our Isabelle proofs leave as named assumptions standard, and has anyone formalized them?

Tags:
- [READ a–b/n] means I read lines a to b of an n-line source (or the whole thing when no range is given).
- [RAN] means I ran the command named.
- [CLAIMED] means the source says it and I did not check.
- [INFERRED] means my own reasoning.

Nothing was built. No Lean, EasyCrypt or Isabelle ran. Every statement below about "proved" rests on reading statements and READMEs and on `grep` for `sorry`/`axiom`, not on a build.

## 0. Answer

1. **The computational assumptions are standard, with two notes.** RLWE/MLWE and Module-SIS are textbook. Decisional NTRU with Falcon-type keys is the usual assumption for NTRU trapdoors, but it now sits close to a new asymptotic quantum result (§4.1). Hint-RLWE is not an assumption at all: it is a theorem under RLWE, with a proof nobody has mechanized.
2. **Almost every statistical fact we use has now been machine-checked in Lean 4, mostly since September 2026.** Three independent artifacts cover smoothing-parameter bounds, Banaszczyk tails, convolution, uniformity modulo a sublattice, the Klein/GPV sampler and Rényi divergence (§1). None is in Isabelle. The AFP has no discrete Gaussian, no smoothing parameter, no Poisson summation, no Rényi divergence, no SIS and no NTRU [RAN grep over afp-2026-12-20, §1.4].
3. **Not formalized anywhere that I found:** Hint-MLWE ≤ MLWE (KLSS23 Thm 1), its adaptive version (2026/1585), the linear-image theorem (GMPW20 Thm 3.1), the Micciancio–Peikert gadget preimage sampler, Mitaka's hybrid sampler, and the V3S projection lemma (one Lean repository states it and proves nothing).
4. **Formalizing forced corrections in the sources.** Two of our canonical papers print a smoothing-parameter definition that, as I read them, disagrees with their own bound by a factor of √(2π) or 2π (§4.2). The AFP Kyber author found the published δ wrong. EasyCrypt's Dilithium proof found a gap in CMA-to-NMA. So a reviewed formal statement is worth more than a citation.
5. **Plan (§5):** keep four games as the only computational assumptions; state every statistical fact as a closed proposition about defined distributions (not about abstract samplers); prove the cheap layer in Isabelle (one-dimensional Gaussians and products, Rényi for pmfs, the exact conditional-Gaussian identity); port the expensive layer from Lean only if the paper needs "no statistical assumptions".

## 1. What exists

All repositories were cloned today (shallow) into `<scratch>` and read there.

### 1.1 Lean 4

| Artifact | What it has that we need | Fidelity | Size, licence, date |
|---|---|---|---|
| **anthropics/formal-math `lattices/`** (the "galactic" paper and three companions; the Lean artifact is on GitHub, not in paperbin) | Smoothing parameter and flatness factor for any discrete lattice in a Euclidean space; MR07 Lemmas 3.2, 3.3, 4.1, 4.2; GPV08 Lemma 3.1 (η ≤ ‖B̃‖·…) and Theorem 4.1 (SampleD); Banaszczyk Lemma 1.5 for cosets; MP12 Lemma 2.8 (subgaussianity); Reg09 Claim 2.13 and Corollary 3.10; discrete-plus-continuous convolution; leftover hash lemma (DORS08 2.1); MP13 Theorem 3.8; worst-case reductions (Reg09, BLPRS13, PRS17) as cited results with proofs | Full proofs [CLAIMED by README: "They assume no conjecture and no published theorem"; only `Challenge/` has `sorry`]. Statements written and checked by AI; "That the statements say what the papers say is for the reader to judge" [READ README 88/88]. Problems are worst-case/average-case *search* problems on a word RAM, not advantage games | 870,854 lines in `proof/` [RAN wc]; Lean 4.34.1; Apache-2.0; commit 6bb031d, 2 Dec 2026 |
| **GaPhil/falcon-proof** | Lean proof of "A Closer Look at Falcon" (2024/1769): Rényi divergence for PMFs (probability preservation, multiplicativity, data processing, relative-error lemma); discrete Gaussians on ℤⁿ and q-ary lattices; Poisson summation on ℤⁿ; MR07 Lemma 4.4; GPV08 Lemma 3.1; Rényi uniformity of u + v·h for an NTRU lattice (`cor2`); Klein sampler and ffSampling with relative-error bounds; NTRU trapdoor lemma for an abstract (F, G); UF-CMA and SUF-CMA of Falcon⁺ down to R-ISIS | Full proofs [CLAIMED README; RAN grep: no `sorry`, no `axiom`]. Only assumption: concrete hardness of R-ISIS and R-SPISIS as hypotheses. NTRUSolve not modelled | about 21,000 lines [RAN wc]; Lean 4.34.1; **no LICENSE file** [RAN ls]; commit 85cbb04, 16 Dec 2026 |
| **Verified-zkEVM/VCV-io `LatticeCrypto/`** | LWE as a generic "noisy learning" game (matrix, module, ring forms); SIS and SelfTargetMSIS games; ML-KEM ideal K-PKE IND-CPA ≤ 2·MLWE + 2·MLWE with named reductions; ML-DSA EUF-CMA; generic GPV hash-and-sign in the ROM over an abstract preimage-sampleable function; D_{ℤ,σ,μ} with Poisson-summation bound on its normalizer; Rényi divergence on measures (`ToMathlib/Probability/Divergence/Renyi.lean`) | Game definitions are close to CryptHOL's. Falcon EUF-CMA is **not** stated: the file says the PSF regularity hypothesis is not established for Falcon [READ Falcon/Security.lean 222/222]. FO transform is defined, no IND-CCA theorem [RAN grep]. The lift from ℤ to the NTRU coset Gaussian "remains future work" [READ DiscreteGaussian.lean 345/345] | 24,060 lines in `LatticeCrypto/`, 12,991 in `GPVHashAndSign/` [RAN wc]; Lean 4.36.0; Apache-2.0; commit 073e599, 20 Dec 2026 |
| **etairi/geometric-gaussian-lhl** (ePrint 2026/2180, not in the mirror; added to WANTED.md) | Smoothing bounds for kernel lattices of Gaussian matrices over number fields; Gaussian leftover hash lemma; SIS → k-SIS reduction as a finite program with Gaussian sampling and hints | Full proofs [CLAIMED README; RAN grep: no `sorry`/`axiom`]. I read only the README | 81,869 lines; Lean 4.36.0; Apache-2.0; commit 6cc358a, 5 Dec 2026 |
| **leanprover/SampCert** (arXiv 2412.01671, now in paperbin) | Verified sampler for the discrete Gaussian on ℤ (Canonne–Kamath–Steinke); Rényi divergence; zCDP | Full proofs, deployed at AWS [CLAIMED abstract]. One-dimensional only; DP conventions | 18,480 lines; Apache-2.0 |
| ArkLib `Data/Lattices/ModuleSIS.lean` | Module-SIS with the norm as a parameter | Definition only [CLAIMED issue text; file exists in `~/dev/ArkLib-pr`] | — |
| Praz314159/JL-lean | The Johnson–Lindenstrauss projection lemmas behind LNP22's approximate range proof (ancestor of ENP24 Lemma 2) | **Statements only**: "nothing is proved yet by design"; analytic gaps are named hypotheses [CLAIMED README via search] | Lean 4.31 |
| TauCeti (project) | Poisson summation over a general lattice and its dual | [CLAIMED file header via search; not cloned] | — |
| CatCrypt (ePrint 2026/604) | A catalogue of over a hundred schemes in Lean/SSProve style, including ML-KEM, ML-DSA, FN-DSA and "GPV08 lattice IBE" | Breadth-first catalogue; I read only the list [READ 2026-604 lines 260–455/833] and did not open any statement, so I would not rely on it | — |
| Mathlib | ℤ-lattices, covolume, Minkowski, one-dimensional Poisson summation, Jacobi theta, real Gaussian measures, KL divergence | No smoothing parameter, no lattice Gaussian, no Rényi [CLAIMED by VCV-io Renyi.lean header: "Mathlib … has no Renyi divergence at all"] | — |

### 1.2 EasyCrypt and Jasmin

| Artifact | Content | Fidelity |
|---|---|---|
| **formosa-libjade** | EasyCrypt specifications of FIPS 203 and FIPS 204 with security theorems: ML-KEM IND-CCA in the ROM for 768 and 1024; ML-DSA EUF-CMA in the ROM (hedged signing, with leakage) for 44, 65, 87. Jasmin AVX2 implementations proved equivalent to the specifications | [READ README lines 40–56 and `docs/assurance.md` "Security of the specification", fetched today]. Classical ROM. MLWE is a game, as below. L5 read the CRYPTO 2024 paper (2024/843) behind the ML-KEM part; I did not read the proof scripts |
| **formosa-crypto/dilithium** (ePrint 2023/246) | Dilithium EUF-CMA in the ROM; fixed the CMA-to-NMA gap. `MLWE.eca` (39 lines) and `SelfTargetMSIS.eca` (38 lines) are the assumption games | Full proof, 14,755 lines [RAN wc]. Assumptions are games with abstract distributions `dR`, `dS`. No LICENSE file [RAN ls] |
| ePrint 2025/1562 (Barbosa, Kannwischer, Lim, Schwabe, Strub) | EasyCrypt-verified upper bound on the ML-KEM decryption-failure event used in the literature (the heuristic one), and a non-heuristic bound for FrodoKEM | [READ abstract and lines 117–199/1063] |
| Saber PKE (ePrint 2022/351) | IND-CPA and δ-correctness under module-LWR variants | [READ search snippet] |
| EasyPQC (ePrint 2021/1253) | GPV08 IBE in the QROM over an **abstract** preimage-sampleable function ("Sample samples x from a distribution D such that f(x) is uniform, and f⁻¹(y) samples from D conditioned on f(x) = y") | [READ lines 796–836/2663]. The lattice facts are the PSF axioms, exactly what we propose to do. L7 reports Unruh's claim that the tool is unsound [CLAIMED] |
| AutoLWE (ePrint 2018/765) | Symbolic prover for LWE-based schemes (dual Regev, GPV IBE, trapdoors) with leftover-hash and trapdoor facts as built-in rules | [READ abstract via search; not read further] |

### 1.3 Rocq, HOL Light, F*, protocol tools

- **Rocq + SSProve, "Verified Pythagorean Composition" (ePrint 2026/1671):** noise flooding for approximate FHE, with a relational logic that composes conditional KL costs over q adaptive queries and converts to statistical distance once, giving √(qn)/(2γ) instead of a linear loss [READ lines 1–60/2128]. This is the nearest machine-checked relative of the Q-fold hint argument in C1's Hyb4/Hyb5.
- **HOL Light:** mlkem-native and s2n-bignum prove assembly routines of ML-KEM functionally correct; there is no security statement [READ README via search].
- **F*/hax (libcrux), Aeneas + Lean (SymCrypt):** implementation correctness of ML-KEM and ML-DSA against executable specifications; no security proofs [READ search snippets].
- **CryptoVerif (post-quantum sound), PQ-Squirrel:** protocols over an abstract IND-CCA KEM; no lattice content [READ search snippets; L7 §1.3].
- **Agda, HOL4:** nothing found [RAN one search].

### 1.4 Isabelle and the AFP (afp-2026-12-20 on the build host, grepped read-only)

| Entry | Relevance |
|---|---|
| CRYSTALS-Kyber_Security (Kreuzer; 2,642 lines; BSD) | `MLWE.thy`: locale `module_lwe` with `game`, `game_random`, `advantage`. The error law is hard-wired to the centred binomial `beta`, the matrix is k×k (or (k+1)×k by an option-type trick) [READ MLWE.thy 1–140]. IND-CPA of an idealized Kyber PKE; see L5 for the gap to FIPS 203 |
| CRYSTALS-Kyber (4,118 lines) | Quotient ring type `'a qr`, NTT at q = 7681 [L7] |
| LLL_Basis_Reduction (10,983 lines) | Lattices as integer spans, Gram–Schmidt orthogonalization with proofs. The natural base for ‖B‖_GS |
| CVP_Hardness, Babai_Nearest_Plane, Minkowskis_Theorem, Hidden_Number_Problem, Coppersmith_Method | Lattice algorithms and NP-hardness; no probability on lattices |
| Differential_Privacy (Sato; 6,405 lines) | DP divergence, Laplace mechanism. No Rényi, no discrete distributions |
| Concentration_Inequalities | Bennett, Bernstein, McDiarmid, Efron–Stein. No subgaussian vectors |
| Theta_Functions (5,475 lines) | Jacobi theta, triple product, heat equation. I found no inversion formula θ(−1/τ) and no Poisson summation [RAN grep] |
| Oneway2Hiding, Compressed_Oracles | QROM lemmas; see L7 |
| CryptHOL, Game_Based_Crypto | No statistical-distance constant [RAN grep for `statistical_distance`, `total_variation`: no hit in CryptHOL, Game_Based_Crypto, Constructive_Cryptography, Sigma_Commit_Crypto or HOL-Probability] |

Outside the AFP: Sato, "Formalization of Rényi Differential Privacy in Isabelle/HOL" (arXiv 2610.25636, draft, now in paperbin): f-divergences and Rényi divergence for general measures, Gaussian mechanism, 18,043 lines [READ abstract, Table 1, the `Renyi-divergence` definition]. Not in the AFP release we have [RAN grep "renyi": no hit].

## 2. Per assumption

Effort figures are guesses for one person fluent in Isabelle. "Lean concordance" names the Lean theorem a future Isabelle statement should be compared with.

### 2.1 RLWE / MLWE (decision)

| | |
|---|---|
| Standard? | Yes. Lyubashevsky–Peikert–Regev (ePrint 2012/230) for rings; Langlois–Stehlé (DCC 2015) for modules. C1 uses rank 1 over X^4096+1 with Gaussian secret and error, 2 samples at width σ0 and 4 at σ_r [READ theorem.md 191/191]. TSKE uses MLWE_{k,k,q} with secret and error from D_h (a sum of dealer Gaussians) and MLWE_{k+1,k,q} with χ_r [READ spec.md 148–166/275] |
| Canonical statement | 2026/1585 Def. 2; 2023/623 Def. 2; 2026/021 Def. 11 with Q1 = Q2 = 0 |
| Formalized | As a **game**: AFP `module_lwe` (Isabelle, fixed centred binomial); EasyCrypt `MLWE.eca` (abstract `dR`, `dS`); VCV-io `NoisyLearning.Problem` (Lean). As a **worst-case problem with reductions**: formal-math (Regev's reduction and successors, [CLAIMED]) |
| Reuse | Copy the 150-line shape of AFP `MLWE.thy` and make the coordinate law a locale parameter. Importing it verbatim does not work: `beta` is fixed and the dimensions are tied to Kyber's types |
| Effort | 1–3 days for the locale; nothing to prove |

### 2.2 Module-SIS

| | |
|---|---|
| Standard? | Yes (Langlois–Stehlé). C1 uses it only in Theorem 2′, in Hermite normal form: a short nonzero kernel vector of [1 ∣ a ∣ b − β] of norm ≤ 2B_z |
| Canonical statement | 2023/623 Def. 1; ENP24 Def. 2 (RSIS) |
| Formalized | Games: VCV-io `SIS.matrixProblem` (norm as a Boolean predicate), ArkLib `ModuleSIS`. EasyCrypt has only SelfTargetMSIS. formal-math has Module-SIS as an algorithmic problem |
| Reuse | Write the game (20 lines). The norm must be the ℓ2 norm of centred coefficients; that is the one thing to review |
| Effort | 1 day |

### 2.3 NTRU: the decisional assumption and trapdoor quality

| | |
|---|---|
| Standard? | The decisional assumption (h = f/g against uniform) with Gaussian f, g of width about 1.17·√(q/2d) is the assumption behind Falcon-style key generation. It is weaker-standing than RLWE. See §4.1 for the new asymptotic result at key norm √q. Trapdoor quality (‖T‖_GS ≤ 1.17√q) is not an assumption: key generation checks it and retries |
| Canonical statement | 2026/021 Def. 1 and Lemma 6 [READ p. 7 as an image]; 2024/1769 Lemma 3 |
| Formalized | falcon-proof: NTRU lattice, det = qⁿ, Lemma 3 for a key generator "that returns any valid (F, G)", and Rényi uniformity of u + v·h (`Lattice/Cor2.lean`, `Instance/TpdGen.lean`) [READ statements]. VCV-io: `ntruSISProblem`, `ntruPSFCollisionProblem`, an executable NTRUSolve (801 lines; I did not read what is proved about it). formal-math: NTRU lattice and its canonical filtration. **Nobody states the decisional game** |
| Reuse | Write the game. Two review points [INFERRED]: (a) C1's Hyb3 programs h_id from the *trapdoor generator*, whose output is f/g conditioned on the quality check passing, so the reduction to Def. 1 loses a factor 1/Pr[check passes]; either the game samples from the generator, or the bound carries that factor. (b) 2026/021 Lemma 6 asserts indistinguishability "based on NTRU" without this factor |
| Effort | Game: 1 day. Proving that a concrete generator meets the GS bound: unnecessary if the check is in the scheme |

### 2.4 Hint-MLWE and adaptive Hint-MLWE

| | |
|---|---|
| Standard? | It is a theorem, not an assumption: Hint-MLWE ≤ MLWE with a loss (d + m)·2ε when 1/σ² = 2(1/σ1² + B/σ2²) and σ ≥ √2·η_ε(ℤⁿ) (KLSS23 Thm 1 [READ 2023/623 lines 583–612, 664–690/2656]). ENP24 Thm 1 gives the spectral form; 2026/021 Lemma 10 adapts it; 2026/1585 Thm 1 is the adaptive version [READ statement list only] |
| Formalized | **No.** No hit for Hint-MLWE in any prover [RAN search]. The nearest are the SIS → k-SIS reduction in geometric-gaussian-lhl (hints as Gaussian preimages) and the KL composition of 2026/1671 |
| Reuse | Put the **Hint-RLWE game** on the right-hand side of Theorem 1 and leave "≤ RLWE" on paper. This also keeps the w.o.p. spectral bound B_hint and the factor-d discrepancy in 2026/021 Lemma 10 (noted in theorem.md) out of the formal statement |
| Effort to prove it | The proof needs (i) the exact conditional-Gaussian identity (ENP24 Lemma 1; elementary), (ii) non-spherical convolution on ℤⁿ, which needs Poisson summation for a general quadratic form, (iii) the game hops. 5,000–9,000 lines, 3–5 months [INFERRED] |

### 2.5 Discrete Gaussian facts

| Fact | Standard? Canonical statement | Formalized (Lean concordance) | Isabelle effort |
|---|---|---|---|
| Smoothing parameter, definition and bound for ℤⁿ | MR07 Def. 3.1, Lemma 3.3; 2023/623 Def. 5, Lemma 4 | formal-math `smoothingParameter`, `eta_le_lam`, `Euclid.eta_integerLattice_le`, `etaZ_mem`; falcon-proof `smoothingL`, `lemma4` | From scratch, ℤⁿ only: 2,500–4,000 lines, 4–8 weeks. Factorizes into the one-dimensional case |
| η_ε(Λ(B)) ≤ ‖B‖_GS·η_ε(ℤⁿ) | GPV08 Lemma 3.1; 2026/021 Lemma 1 | formal-math `eta_le_maxGramSchmidtNorm`; falcon-proof `gpv08_lemma31` | Needs dual lattices and Poisson summation on a general lattice: 5,000–10,000 lines, 3–6 months. Gram–Schmidt from LLL_Basis_Reduction |
| D_{Λ,σ} mod Λ′ is 2ε-uniform when σ ≥ η_ε(Λ′) | GPV08 Cor. 2.8; 2026/021 Lemma 3 | formal-math `pr_cosetLaw_coset` (exact coset probability) with `NearConst` (near-constant coset mass), which together give it [INFERRED; I did not find the corollary stated]; falcon-proof `lemma9`/`cor2` (Rényi form) | Included in the row above |
| Coset mass ρ_s(Λ + c) ∈ [1 − ε, 1 + ε]·sⁿ/det Λ | MR07 Lemma 4.4 (implicit) | falcon-proof `lemma5`; formal-math `Lattice/Gauss/Mass/Coset.lean` | ℤⁿ: in the first row. General Λ: second row |
| Convolution, spherical on ℤⁿ | Peikert 2010 Thm 3.1; 2026/021 Lemma 5 (8ε) | formal-math has discrete + continuous (`tv_mix_add_le`) and a discrete Gaussian with Gaussian centre (`proportional_lintegral_latticeLawOp`); I did not find the discrete + discrete statement [READ extracts of Conv.lean] | Spherical on ℤⁿ factorizes: 1,500–3,000 lines on top of the first row |
| Convolution, non-spherical | 2023/623 Lemma 3 (2ε) | Not found as stated | See §2.4 |
| Tail bounds | Banaszczyk 1993 Lemma 1.5; Lyubashevsky 2012 Lemma 4.4; 2023/623 Lemmas 1–2 | formal-math `gaussianWeight_tail`, `gaussianMass_tail`, `subgauss_latticeGaussian`; falcon-proof `lemma2` | ℤⁿ: 1,000–2,000 lines |
| Linear image T·D_{A,S} ≈ D_{TA,TS} | GMPW20 Thm 3.1 [READ 2020/337 lines 500–532/1681] | **Not found** in any cloned repository [RAN grep "GMPW", "2020/337"]. formal-math has smoothing under linear images (`eta_le_of_linearImage`), which is a different statement | 3,000–6,000 lines after the general-lattice row. Avoid: C1 as written needs only the special cases above |
| Exact conditional law of s given hints M_i·s + y_i | ENP24 Lemma 1 ("statistically identical") [READ 2024/959 lines 729–760/4056] | Not found | Elementary (completing the square on ℤⁿ): 1,000–2,000 lines, 2–4 weeks. Worth doing ourselves |

### 2.6 Preimage sampling and trapdoors

| | |
|---|---|
| Standard? | GPV08 Thm 4.1 (SampleD) and the regularity lemma are standard. Falcon's fast Fourier sampler and Mitaka's hybrid sampler are implementations whose exactness is **not** standard: ePrint 2026/3113 states that "the algorithm the FALCON specification prescribes already approximates the one the proof analyzes, even under exact arithmetic" [READ abstract] |
| Canonical statement | GPV08 Thm 4.1; 2026/021 Lemmas 1, 3, 4; Micciancio–Peikert 2011/501 Thm 5.5 for gadget trapdoors |
| Formalized | Klein/SampleD: formal-math `GPV08.theorem_4_1` (total variation ≤ k·(e + 4.02·exp(−πa²)), with an approximate ℤ-sampler as a parameter) [READ SampleD.lean 85/85]; falcon-proof `klein`, `ffSampling`, `lemma7`, `cor1` (Rényi form). Generic hash-and-sign over an abstract PSF with exact regularity: VCV-io `GPVHashAndSign` [READ Basic.lean 1–140/259]; EasyPQC likewise. **Gadget (MP12) preimage sampling: not found.** formal-math's MP12 files are Theorem 3.1 (decision to search) and Lemma 2.8. **Mitaka: not found** |
| Reuse | Give SamplePre the interface of a preimage-sampleable function with an explicit ε (statement G6 below). Port the *statement shape* from VCV-io's `PreimageSampleableFunction.Regularity`, weakened from equality to ε-closeness |
| Effort to prove it | Klein sampler on a general basis: 2,000–4,000 lines after the general-lattice layer. The fixed-point Falcon sampler: do not attempt; 2026/3113 [READ abstract] and 2026/2902 [READ abstract via search: "The floating-point signer's analysis is left open"] show the analysis is still moving |

### 2.7 V3S projection proof (ENP24)

| | |
|---|---|
| Standard? | The lemma is LNP22 Lemma 2.8/2.9 as restated in Nguyen's thesis (ENP24 Lemma 2: for ‖s‖ ≥ b, Pr_R[‖R·s + y mod q‖ < ½·b·√26] < 2⁻¹²⁸, 256 rows) [READ 2024/959 lines 1556–1580]. 2026/1920 Lemma 4.1 generalizes it with functions α(k, λ), β(k, λ) defined by two tail conditions [READ lines 1160–1200/4470]. Established in the lattice-ZK literature; the constants come from a numerical tail computation |
| Formalized | Statement only: JL-lean ("nothing is proved yet by design") |
| Reuse | Keep V3S as an ideal functionality, as L22 §7 already plans; then no projection lemma enters the Isabelle theory. ENP24 Thm 3 and its parameters for our n and t stay a paper obligation |
| Effort to prove it | The lift from a JL bound over ℤ to the mod-q statement (2026/1920 Lemma 4.1, given α and β): 600–1,200 lines, 2–3 weeks. The concrete constants for 256 or 384 rows need certified numerics: 1–2 months |

### 2.8 Rényi divergence

| | |
|---|---|
| Standard? | Yes: Bai et al. (ePrint 2015/483), Prest 2017. C1's Theorem 1 as written uses only statistical distance; Rényi enters if the sampler's precision or the Q-fold hint loss is argued that way |
| Formalized | Lean: falcon-proof `Renyi/PMF.lean` (PMFs, with the relative-error lemma of Prest); VCV-io `Renyi.lean` (measures; probability preservation, data processing, tensorization, max-divergence, comparison with total variation); SampCert. Isabelle: Sato's draft (general measures, 18,043 lines, not in the AFP). Rocq: 2026/1671 uses conditional KL |
| Reuse | For pmfs the theory is small. Write it ourselves and compare statements with falcon-proof `lemma13`, `lemma14` |
| Effort | 800–1,500 lines, 1–2 weeks |

### 2.9 FO in the QROM, and ML-KEM

| | |
|---|---|
| FO, QROM | AFP has semi-classical O2H and compressed oracles; the only machine-checked QROM FO is Unruh's in qrhl-tool, with an injectivity axiom. See L7 for the plan and estimate. Nothing new found today except bounty-driven Lean work (MuncleUscles/pq-theory) that I would not cite |
| ML-KEM correctness and CPA/CCA | EasyCrypt: formosa-libjade now states IND-CCA in the ROM for its FIPS 203 specification at 768 and 1024 [READ README]; L5 could only confirm the 2023 draft. Correctness bound: 2025/1562. Isabelle: AFP idealized Kyber PKE, IND-CPA and HHK δ. Lean: VCV-io ideal K-PKE IND-CPA; no CCA theorem. See L5 for fidelity |
| Reuse | Unchanged from L5: assume IND-CCA of the KEM as a game and cite EasyCrypt. Update the citation to libjade's FIPS 203 theorem after someone reads `MLKEMSecurity.ec` |

## 3. Draft Isabelle statements for review

**These are drafts. They have not been built.** Their purpose is to let ember compare each formal statement with the paper statement beside it. Vectors are HOL-Analysis `('a, 'n) vec`; if we reuse Gram–Schmidt from LLL_Basis_Reduction, statements G2, G3 and G6 move to Jordan_Normal_Form vectors.

### 3.0 Conventions

```isabelle
(* Statistical distance at most ε, in the form game hops use. For lossless p, q on a
   countable type this is SD(p, q) ≤ ε; that equivalence is a lemma to prove (one page). *)
definition close :: "real ⇒ 'a spmf ⇒ 'a spmf ⇒ bool" where
  "close ε p q ⟷ (∀D :: 'a ⇒ bool spmf. ¦spmf (p ⤜ D) True − spmf (q ⤜ D) True¦ ≤ ε)"

(* Standard-deviation normalization, as in 2026/021: ρ_σ,c(z) = exp(−(z − c)² / (2σ²)). *)
definition rho :: "real ⇒ real ⇒ int ⇒ real" where
  "rho σ c z = exp (− (of_int z − c)⇧2 / (2 * σ⇧2))"

definition dgauss :: "real ⇒ real ⇒ int pmf" where            (* D_{ℤ,σ,c} *)
  "dgauss σ c = embed_pmf (λz. rho σ c z / (∑⇩∞z. rho σ c z))"

definition dgauss_vec :: "real ⇒ (int, 'n::finite) vec pmf" where   (* D_{ℤⁿ,σ} *)
  "dgauss_vec σ = map_pmf vec_lambda (Pi_pmf UNIV 0 (λ_. dgauss σ 0))"

(* η_ε(ℤⁿ) in units of σ: least s with ρ_{1/(2πs)}(ℤⁿ ∖ 0) ≤ ε. See §4.2 for why 2π. *)
definition eta_Z :: "nat ⇒ real ⇒ real" where
  "eta_Z n ε = Inf {s. 0 < s ∧
     (∑⇩∞w∈{w::int list. length w = n ∧ w ≠ replicate n 0}.
        exp (− 2 * pi⇧2 * s⇧2 * (∑x←w. (of_int x)⇧2))) ≤ ε}"
```

A coset Gaussian is the product Gaussian conditioned on the syndrome, which needs no lattice theory:

```isabelle
definition syn :: "int ⇒ ((int,'n) vec,'k) vec ⇒ (int,'n) vec ⇒ (int,'k) vec" where
  "syn q F x = (χ i. (F *v x) $ i mod q)"

definition coset_gauss :: "int ⇒ ((int,'n::finite) vec,'k::finite) vec ⇒ real ⇒ (int,'k) vec ⇒ (int,'n) vec pmf" where
  "coset_gauss q F σ y = cond_pmf (dgauss_vec σ) {x. syn q F x = y}"      (* D_{Λ_q^y(F),σ} *)
```

### 3.1 Computational assumptions: the games are the assumptions

No `assumes` clause. The advantage is a term on the right of a bound, as in `Threshold_Release.thy`.

**A1. RLWE/MLWE.** Paper (2026/1585 Def. 2; 2026/021 Def. 11 at Q1 = Q2 = 0): distinguish (A, A·s + e) from (A, u), with A uniform in R_q^{m×k}, s ← χ^k, e ← χ^m, u uniform.

```isabelle
locale mlwe =
  fixes χ :: "'r::{comm_ring_1,finite} pmf"          (* law of one ring element, already reduced mod q *)
begin
abbreviation "vecs ≡ map_pmf vec_lambda (Pi_pmf UNIV 0 (λ_. χ))"
definition real_game :: "((('r,'k::finite) vec,'m::finite) vec ⇒ ('r,'m) vec ⇒ bool spmf) ⇒ bool spmf" where
  "real_game 𝒜 = do { A ← spmf_of_set UNIV; s ← spmf_of_pmf vecs; e ← spmf_of_pmf vecs; 𝒜 A (A *v s + e) }"
definition rand_game where
  "rand_game 𝒜 = do { A ← spmf_of_set UNIV; u ← spmf_of_set UNIV; 𝒜 A u }"
definition adv where "adv 𝒜 = ¦spmf (real_game 𝒜) True − spmf (rand_game 𝒜) True¦"
end
```
Review: C1 instantiates k = 1 with m = 2 (width σ0) and m = 4 (width σ_r). `χ` must be the image in R_q of D_{R,σ}, coefficient-wise `dgauss σ 0`. For TSKE's D_h, define χ as the exact h-fold sum of dealer Gaussians rather than as a Gaussian of width √h·σ_d; then no smoothing argument enters the security theorem.

**A2. Decisional NTRU.** Paper (2026/021 Def. 1): Adv = |Pr[1 ← 𝒜(f·g⁻¹)] − Pr[1 ← 𝒜(h)]|, (f, g) ← χ² conditioned on g invertible in R_q, h ← R_q.

```isabelle
definition ntru_real :: "'r pmf ⇒ ('r ⇒ bool spmf) ⇒ bool spmf" where
  "ntru_real χ 𝒜 = do {
     (f, g) ← spmf_of_pmf (cond_pmf (pair_pmf χ χ) {(f, g). g dvd 1});
     𝒜 (f * (THE g'. g * g' = 1)) }"
definition ntru_rand :: "('r::finite ⇒ bool spmf) ⇒ bool spmf" where
  "ntru_rand 𝒜 = do { h ← spmf_of_set UNIV; 𝒜 h }"
definition ntru_adv where "ntru_adv χ 𝒜 = ¦spmf (ntru_real χ 𝒜) True − spmf (ntru_rand 𝒜) True¦"
```
Review: this is Def. 1 verbatim. The scheme's keys come from the trapdoor generator, so either replace the conditioning set by the generator's acceptance set (quality check included) or carry the factor 1/Pr[accept] (§2.3).

**A3. Module-SIS in Hermite normal form.** Paper (C1 Theorem 2′): a nonzero z of norm ≤ 2B_z with [1 ∣ a ∣ b′]·z = 0.

```isabelle
definition msis_game :: "(('r,'m) vec ⇒ real) ⇒ real ⇒ (('r::{comm_ring_1,finite},'m::finite) vec ⇒ ('r,'m option) vec spmf) ⇒ bool spmf" where
  "msis_game nrm β 𝒜 = do {
     a ← spmf_of_set UNIV;                                  (* the uniform part of the row *)
     z ← 𝒜 a;
     return_spmf (z ≠ 0 ∧ z $ None + (∑j∈UNIV. a $ j * z $ Some j) = 0
                  ∧ nrm (χ j. z $ Some j) ≤ β ∧ … ) }"
```
Review: `nrm` must be the ℓ2 norm of centred coefficient vectors, and the bound must cover the `None` coordinate too; the elision is deliberate, this one needs the coefficient embedding fixed first.

**A4. Hint-RLWE.** Paper (2026/021 Def. 11 with Q2 = 0; KLSS23 Def. 7 with d = 1): (a, b, {(c_i, z_i)}_{i<Q}) with b = a·s_0 + (s_1, …, s_m) against b uniform, where s ← D_{σ_s}^{m+1}, c_i ← 𝒞, z_i = c_i·s + y_i, y_i ← D_{σ_1}^{m+1}. In both worlds the hints are about the same s.

```isabelle
locale hint_rlwe =
  fixes D_s D_1 :: "'r::{comm_ring_1,finite} pmf"     (* coordinate laws of secret and of hint mask *)
    and 𝒞 :: "'r pmf"                                 (* challenge law, Decomp_0 of a uniform element *)
    and Q :: nat
begin
definition hints :: "('r,'m::finite option) vec ⇒ ('r × ('r,'m option) vec) list spmf" where
  "hints s = spmf_of_pmf (replicate_pmf Q (do {
     c ← 𝒞; y ← map_pmf vec_lambda (Pi_pmf UNIV 0 (λ_. D_1));
     return_pmf (c, (χ j. c * s $ j) + y) }))"
definition game :: "bool ⇒ (('r,'m) vec ⇒ ('r,'m) vec ⇒ ('r × ('r,'m option) vec) list ⇒ bool spmf) ⇒ bool spmf" where
  "game real 𝒜 = do {
     a ← spmf_of_set UNIV;
     s ← spmf_of_pmf (map_pmf vec_lambda (Pi_pmf UNIV 0 (λ_. D_s)));
     u ← spmf_of_set UNIV;
     hs ← hints s;
     𝒜 a (if real then (χ j. a $ j * s $ None + s $ Some j) else u) hs }"
definition adv where "adv 𝒜 = ¦spmf (game True 𝒜) True − spmf (game False 𝒜) True¦"
end
```
Review: (i) Fig. 3 of 2026/021 (the law P_β) is a figure and did not survive text extraction; I took P_β from theorem.md's description. Check it against the figure. (ii) C1 uses m = 1 and the pair (s′, s). (iii) The challenges are sampled by the game, not chosen by the adversary; C1's Hyb5 argues that adaptivity of the *height* does not bias c_i. If that argument is doubted, the adaptive game of 2026/1585 Def. 8 is the one to state.

### 3.2 Statistical facts: closed propositions, collected in one locale without parameters

A locale with no `fixes` and closed assumptions can be interpreted exactly when the statements are provable. Each is true or false on its own; none can be made vacuous by an odd instantiation.

```isabelle
locale lattice_facts =
  assumes G1_eta_bound:                (* MR07 Lemma 3.3 for ℤⁿ; scripts/v2.py line 4 *)
    "⋀n ε. ⟦0 < n; 0 < ε⟧ ⟹ eta_Z n ε ≤ sqrt (ln (2 * n * (1 + 1/ε)) / pi) / sqrt (2 * pi)"

  and G4_convolution:                  (* 2026/021 Lemma 5, spherical, on ℤⁿ *)
    "⋀(σ0::real) σ1 ε. ⟦0 < ε; ε ≤ 1/2; σ0 ≥ eta_Z CARD('n) ε;
        sqrt (1 / (1/σ0⇧2 + 1/σ1⇧2)) ≥ eta_Z CARD('n) ε⟧ ⟹
      close (8 * ε)
        (spmf_of_pmf (do { x0 ← dgauss_vec σ0; x1 ← dgauss_vec σ1; return_pmf (x0 + x1) }))
        (spmf_of_pmf (dgauss_vec (sqrt (σ0⇧2 + σ1⇧2)) :: (int,'n::finite) vec pmf))"

  and G5_tail:                         (* 2023/623 Lemma 1 = Lyubashevsky 2012 Lemma 4.4, in units of σ *)
    "⋀(σ::real) t. ⟦0 < σ; 0 < t⟧ ⟹
      measure_pmf.prob (dgauss_vec σ :: (int,'n::finite) vec pmf)
        {x. ∃i. ¦x $ i¦ ≥ t} ≤ 2 * CARD('n) * exp (− t⇧2 / (2 * σ⇧2))"
```
Review of G5: 2023/623 is π-normalized (ρ_c(x) = exp(−π‖x − c‖²) [READ lines 314–317]) and states "Pr[‖x‖∞ < kσ] > 1 − 2n·exp(−πk²)". With σ_π = σ·√(2π) and t = k·σ_π this is the line above [INFERRED]. It agrees with params.md's tail factor √(2·ln(2^κ·d)): t = σ·√(2·ln(2d·2^κ)) gives 2d·exp(−t²/(2σ²)) = 2^−κ, up to the constant 2 inside the logarithm.

Statements that involve a q-ary lattice and a trapdoor basis:

```isabelle
  and G2_regularity:                   (* 2026/021 Lemmas 1 + 3: σ ≥ ‖T‖_GS · η_ε(ℤⁿ) ⟹ F·x is 2ε-uniform *)
    "⋀q F T g σ ε. ⟦0 < ε; ε < 1; 1 < q;
        range (syn q F) = {y. ∀i. 0 ≤ y $ i ∧ y $ i < q};      (* F is onto ℤ_q^k *)
        is_basis T {x. syn q F x = 0}; gs_norm T ≤ g;
        σ ≥ g * eta_Z CARD('n) ε⟧ ⟹
      close (2 * ε)
        (spmf_of_pmf (map_pmf (syn q F) (dgauss_vec σ :: (int,'n::finite) vec pmf)))
        (spmf_of_set {y :: (int,'k::finite) vec. ∀i. 0 ≤ y $ i ∧ y $ i < q})"

  and G3_split:                        (* 2026/021 Lemma 4, spherical blocks *)
    "under the hypotheses of G2 for the block F1 and width σ1:
       close (2 * ε)
         (sample (z, x) jointly from the coset Gaussian of [F0 | F1] at y with widths (σ0, σ1))
         (z ← dgauss_vec σ0; x ← coset_gauss q F1 σ1 (y − syn q F0 z); return (z, x))"

  and G6_sample_pre:                   (* GPV08 Thm 4.1 as a PSF interface *)
    "⋀SamplePre. klein_like SamplePre ⟹ under the hypotheses of G2:
       ∀y. close ε_smp (SamplePre F T σ y) (spmf_of_pmf (coset_gauss q F σ y))"
```
`is_basis`, `gs_norm` and the last two statements are written in prose on purpose: they depend on the vector representation chosen, and G6 depends on whether SamplePre is an abstract parameter of the scheme (then G6 is its specification and ε_smp a parameter) or a defined algorithm. I recommend the former. Then the C1 theorem says: for every sampler meeting G6 with error ε_smp, the bound holds with 12Q(ε + ε_smp)-type terms, and the Falcon or Mitaka sampler's ε_smp is a paper obligation.

**G7. Exact conditional law (ENP24 Lemma 1).** Paper: for s ← D_{ℤⁿ,σ_sk}, y_i ← D_{ℤⁿ,σ_i}, z_i = M_i·s + y_i, the pair (s, z) has the same law as (ŝ, z) with ŝ ← D_{ℤⁿ, c, √Σ0}, Σ0 = (σ_sk⁻²·I + Σ_i σ_i⁻²·M_iᵀM_i)⁻¹, c = Σ0·Σ_i σ_i⁻²·M_iᵀ z_i. This is an identity of mass functions (completing the square) and needs a Gaussian with matrix parameter and real centre, defined by the same `embed_pmf` pattern. It should be proved, not assumed (§5).

## 4. Cautions

### 4.1 "Standard" after the November 2026 lattice results

- The Anthropic paper (paperbin `anthropic2026-galactic-quasipoly-quantum-module-lattices-p01.txt`) gives quantum algorithms, quasi-polynomial in the degree, for module lattices of polylogarithmic rank over power-of-two cyclotomic rings. This includes search Module-LWE for every fixed rank at large degree, and "for NTRU lattices modulo q with a key of norm below √q we find the densest rank-one submodule, which contains the key" [READ lines 10–22, 3010–3024, 5366–5376 of 18,296]. "The keys of Falcon are not treated" [READ line 3021].
- The CIRG statement calls the attack galactic and recommends continuing the transition; it also says the significance is asymptotic [READ the first 3,000 characters of the paperbin copy].
- Consequences for us [INFERRED]:
  - Our Isabelle statements are concrete advantage terms, so nothing changes formally.
  - The paper should say "concrete hardness at the stated parameters" and not "negligible for all quantum polynomial-time adversaries, with subexponential security".
  - C1 is the exposed case: rank 1 at degree 4096, with NTRU keys at 1.17·√q. The hypothesis of the paper's Corollary 13.8 is that the geometric mean of f·f̄ + g·ḡ over the embeddings is below q. For Gaussian f, g at Falcon's width I estimate that mean at about 1.045·q (arithmetic mean 1.37·q, ratio exp(ψ(2))/2 ≈ 0.763), so the hypothesis fails narrowly on average. This is a back-of-envelope figure, unchecked; someone should read §13.5 of that paper before the consensus-release paper calls decisional NTRU at this width standard without comment.

### 4.2 Normalization of the smoothing parameter: a real discrepancy in the sources

- 2026/021 defines ρ_σ with exp(−‖x‖²/(2σ²)) and then says η_ε(Λ) is the smallest s with ρ_{1/(√(2π)·s)}(Λ^∨) ≤ 1 + ε, and that η_ε(ℤⁿ) ≤ (1/√(2π))·√(ln(2n(1 + 1/ε))/π) [READ p. 7 rendered as an image].
- These two do not agree [INFERRED]. With that definition η is the classical π-normalized parameter, whose bound for ℤⁿ has no factor 1/√(2π). The printed bound is the right one for standard-deviation units, and it corresponds to ρ_{1/(2πs)}.
- 2024/1769 prints "ρ_{1/s}(Λ* ∖ 0) ≤ ε" for a "(scaled)" smoothing parameter, with a bound that again matches 1/(2πs). The Lean formalization had to choose: falcon-proof defines `dualMassL` with `rhoR (1 / (2 * π * s))` and comments "in the paper's units" [READ LatticeGauss.lean 217–223].
- Our parameter script uses the standard-deviation bound: `eta(n) = sqrt(log(2n(1+1/eps))/pi)/sqrt(2*pi)` [READ `~/dev/pqtr/docs/c1/v2/scripts/v2.py` line 4]. So `eta_Z` above is defined with 2π²·s², which makes G1 the script's formula.
- formal-math and KLSS23 use the π-normalization (ρ_s(x) = exp(−π‖x‖²/s²)). Any statement ported from there carries a factor √(2π) in every width.

### 4.3 Machine-checked is not the same as meaningful

- **ePrint 2026/3244** ("Verified but Vacuous") is about the XOR-then-MAC KEM combiner in EasyCrypt, not about lattices. Its lesson transfers: an LLM produced an EasyCrypt proof of a theorem whose MAC assumption no proposed MAC satisfies, so the bound was trivially true; it "did not detect the issue with the MAC security definition until prompted to instantiate the theorem" [READ abstract, lines 384–400 and 1060–1150 of 1,330]. The check that would have caught it is the one this project already does: instantiate every locale.
- **A lattice instance of the same failure, in VCV-io:** a review of its ML-DSA proof found that the MLWE assumption had been stated with a *uniform* secret, which has zero advantage information-theoretically; the proof was redone over a short-secret model [CLAIMED: text of PR 467 as returned by search; I did not read the diff].
- **A slip in a published assumption file:** `proofs/utils/MLWE.eca` of the EasyCrypt Dilithium artifact declares `op l : { int | 0 < k } as gt0_l`, so the axiom named `gt0_l` constrains k and leaves l unconstrained [READ MLWE.eca 39/39]. It is probably harmless there, but nobody reviewing the 6,000-line proof would see it.
- **AI-written statements.** formal-math, falcon-proof and probably geometric-gaussian-lhl were written largely by models. Their proofs are kernel-checked; their statements are only as good as the reading. Treat them as a second opinion on a statement, not as its definition.
- **Exact versus approximate regularity.** VCV-io's generic GPV theorem assumes the PSF's two sampling orders are *equal* in distribution, and then cannot be instantiated for Falcon. Our G2, G3 and G6 carry an ε for that reason.

## 5. Recommended plan

**Keep as assumptions, reviewed by ember against §3.1** (they are hardness assumptions and cannot be proved):
- A1 RLWE/MLWE, A2 decisional NTRU, A3 Module-SIS (only for Theorem 2′), and A4 Hint-RLWE as a game. Signature, SKE and AEAD advantages are already terms in the bound.
- State in the paper that A4 follows from A1 by 2026/021 Lemma 10 under condition (C4), with the factor-d caveat already recorded in theorem.md.

**Keep as closed statistical propositions in `lattice_facts`, each with its Lean concordance noted in the theory text:** G2, G3 (q-ary lattice with trapdoor) and G6 (sampler specification). They need the general-lattice layer, which is months of work in Isabelle and exists in Lean.

**Prove ourselves, in this order** (each removes an assumption and each is small):
1. `close` and its equivalence with statistical distance; Rényi divergence for pmfs if any hop wants it (1–2 weeks).
2. G7, the exact conditional-Gaussian identity (2–4 weeks). It is the step where the factor 2 and the matrix Σ0 enter, and where our specifications have gone wrong before.
3. The one-dimensional layer: `dgauss`, Poisson summation for Gaussians, η_ε(ℤ), then products. This discharges G1, G4 and G5 (2–3 months in total). Isabelle has Fourier series convergence (AFP `Fourier`) and the characteristic function of the normal law (`char_std_normal_distribution` in HOL-Probability) [RAN grep] but no Poisson summation, so the Gaussian case must be proved directly from those.

**Port from Lean only if a referee asks for zero statistical assumptions:** the general-lattice layer (dual lattice, Poisson summation on a lattice, GPV08 Lemma 3.1, Corollary 2.8, Klein sampler). falcon-proof's `Cited/` and `Sampler/` folders are the smallest self-contained source and already use standard-deviation units, but the repository has no licence file: ask the author before porting proofs. formal-math is Apache-2.0, more general and π-normalized.

**Do not formalize:** worst-case reductions; Hint-MLWE ≤ MLWE (3–5 months, no reuse); the linear-image theorem; the fixed-point Falcon sampler; the V3S constants. Cite them, and cite the Lean artifacts as independent machine checks of the Gaussian lemmas.

**Imports:** nothing can be imported verbatim. The AFP MLWE locale is the template for A1 (copy and generalize, BSD). The PSF interface of VCV-io and EasyPQC is the template for G6 (statement shape only).

## 6. What I did not read or check

- I built nothing. "Full proof" for the Lean artifacts rests on their READMEs and on grep.
- formal-math: I read under 0.1% of `proof/`: README, `Lattice/Smoothing/Smooth.lean` (199/199), statement extracts of `Bounds.lean`, `Conv.lean`, `Tail/Basic.lean`, `Modulo.lean`, `Cited/GPV08/SampleD.lean` (85/85), the first 40 lines of `Cited/MP12/Search.lean`, and a tally of citation tags. I did not read `docs/departures.md`.
- falcon-proof: README, the definitions of `rho`, `rsum`, `prenyi`, `smoothingL`, and the statements `lemma13`, `lemma14`, `cor2`, `lemma4`, `falconTpdGen_lemma3`. No proofs.
- VCV-io: the files named in §1.1; of `SecurityINDCPA.lean` the first 60 of 526 lines; of the GPV development only `Basic.lean` 1–140. I did not read the ML-DSA proof or the PR that corrected its MLWE model.
- geometric-gaussian-lhl: README only. Its paper (2026/2180) is not in the mirror.
- SampCert, ArkLib, JL-lean, TauCeti, CatCrypt, AutoLWE, Saber: descriptions only.
- formosa-libjade: README and one section of `docs/assurance.md`; no `.ec` file. The Dilithium artifact: `MLWE.eca` only.
- Papers: 2026/021 lines 296–376 and 668–760 of 1,983 plus page 7 as an image (Fig. 3 not read); 2023/623 lines 497–535, 583–612, 664–690; 2024/959 lines 729–760, 905–945, 1556–1580; 2020/337 lines 400–440, 500–532; 2026/1920 lines 1–30, 1160–1200; 2026/1585 abstract and statement list; 2024/1769 statement list and lines 500–535; 2026/3113, 2026/1671, 2025/1562 abstracts; 2021/1253 lines 796–836. I did not read Micciancio–Peikert 2011/501 beyond confirming it is in the mirror, nor the Mitaka paper.
- I did not check whether Sato's Isabelle Rényi library is public.
- The NTRU estimate in §4.1 is mine and unchecked.
- Search: 48 Kagi queries; results are in `<scratch>`.

## Files

- This report: `~/dev/dregg-winter-workshop/docs/papers/consensus-release/lanes/L4-crypthol-games/lattice-formalizations.md`
- Added to paperbin (PDF and .txt): `~/paperbin/2026-sato-formalization-renyi-differential-privacy-isabelle-hol-2610.25636.pdf`, `~/paperbin/2024-de-medeiros-et-al-sampcert-verified-foundations-differential-privacy-lean-2412.01671.pdf`
- Added to WANTED.md: ePrint 2026/2180.
- Clones (scratch, may be cleared): `<scratch>`
- Paper text extracts: `<scratch>`
