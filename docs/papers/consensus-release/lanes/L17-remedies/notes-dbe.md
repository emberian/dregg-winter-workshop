# L17 remedies — DBE / distributed monotone-policy encryption from lattices (notes-dbe)

Papers: 2026/3383 (Waters–Wu, BE from plain LWE), 2024/1417 (Champion–Wu, DBE from succinct LWE), 2026/792 (Goyal–Yadugiri, equivocal DBE), 2026/1464 (Champion–Wu, optimal DMPE for DNFs), 2026/1609 (Goyal–Yadugiri, static DPE for DNF + threshold), 2026/1547 (Afshar–Goyal–Yadugiri, silent DPE/TFHE for DNF + threshold). 2025/1600: abstract only, and withdrawn. The parent's note says to skip it.

Short answer: none of the six removes negative result (3) for our parameters (t = 2n/3, n = 100 or 2000), post-quantum, in our threat model. Three things block it at once:
(a) The only threshold results (1609, 1547) are sublinear only when τ = min(t², N−t) is tiny: t = o(N^{1/12}) or N−t = o(N^{1/6}) in 1609, and τ = o(N^{1/16}) in 1547. For us τ = N−t = N/3, so their ciphertexts are polynomially *larger* than trivial: (N/3)^6 or (N/3)^16 times poly(λ). The modulus alone has log q ≥ (N−t)·log N bits.
(b) The security models do not cover our release. 1547 is selective with honestly generated keys only, so no rogue keys. 1609 and 1464 are static: rogue keys are allowed, but honest keys can never be corrupted and the challenge ciphertext can never be partially decrypted by honest keys. Our "honest per-slot seeds released below threshold, after ciphertexts exist" is post-challenge corruption of honest keys, which all three exclude.
(c) Concretely, every decomposed-LWE scheme here puts a vector in Z_q^{4m^5} in the ciphertext. That is about 10^28 bytes even at an insecure n = 128. The plain-LWE BE (3383) has m×m matrices in the ciphertext and is about 1.5 TB at n = 128.

DBE itself is a 1-of-|S| policy (OR). With seed release, the first released or corrupted key opens everything. Getting t-of-n out of it takes C(n, t−1) broadcasts: 10^26.8 at n = 100 and 10^551 at n = 2000.

---

## Notation and what "DBE as a policy" means for us

- A broadcast to set S lets any single member of S decrypt alone with its own sk. That is the 1-of-|S| policy, a disjunction [READ 1609 §1 ¶"Distributed monotone-policy encryption … captures distributed broadcast encryption through the 1-out-of-N policy, STE through a t-out-of-N policy"]. It is not n-of-n.
- n-of-n is a single AND clause. DNF schemes (1609 §5, 1464 §3) cover it succinctly: one clause of width n, with ciphertext independent of the width [READ 1609 Informal Thm 1; 1464 Cor 3.19]. DBE schemes do not.
- t-of-n as a DNF is an OR of C(n,t) AND clauses. 1609 and 1464 have ciphertext *size* independent of the number of clauses. But PreProcess/Encrypt computes one wire value per wire, so their time is linear in the total wire count t·C(n,t) [READ 1609 Constr 5.1 PreProcess steps 1–4; 1464 Constr 3.1 Encrypt "for i∈[ℓ], j∈S_i … u_{i,j}"]. C(100,67) ≈ 10^26.5 and C(2000,1334) ≈ 10^551 [RAN]. 1464 itself says its DNF result "implies a silent threshold encryption scheme … that supports constant thresholds" [READ 1464 §1.1]. So no.
- t-of-n from 1-of-S broadcasts alone means replicated (CNF) sharing. Every maximal unauthorized set U (|U| = t−1) gives an additive share broadcast to [n]∖U. That is C(n, t−1) broadcasts: 10^26.8 and 10^551.2 [INFERRED construction; RAN binomials]. The other route is Shamir shares, each sent to a singleton set. That is the trivial linear scheme, i.e. our construction A.

---

## 2026/3383 — Waters–Wu, Broadcast Encryption from Plain LWE (Dec 2026)

1. **Security notion.** Flexible (= distributed without indices) BE.
   - Construction 3.1 is semi-static: the adversary gets honest public keys, then picks the challenge set from them, and makes no corruption queries [READ Def 2.3, Thm 3.3].
   - Construction 4.3 is adaptive. The adversary may corrupt any honest user before the challenge, but the challenge set must contain no corrupted index [READ Def 2.1 "admissible … {t1..tK} ∩ C = ∅", Thm 4.5].
   - Post-challenge corruption is "unnecessary" in flexible BE because it can be issued before the challenge [READ footnote 4]. For 1-of-n it is trivially fatal anyway: any key in S decrypts.
   - Rogue keys: correctness holds "for all public keys pk_i for i ≠ j", so arbitrary co-recipient keys don't break honest decryption [READ Def 2.1 Correctness]. Security only covers sets of honest keys. With 1-of-n, a rogue key in S decrypts legitimately.
   - There is no key-validity check.
2. **Assumption.** Plain LWE with polynomial modulus-to-noise ratio for Construction 4.3 / Cor 4.6. Construction 3.1 / Cor 3.18 needs a quasi-polynomial ratio. Standard model, no RO [READ Thm 4.5, Cor 4.6, Cor 3.18]. Standard post-quantum (reduces to worst-case GapSVP/SIVP) [READ §1 ¶"This work"].
3. **Setup.** Setup-free: pp is a deterministic function of λ and N (power-of-two q). No CRS, no trust [READ §4 "Parameter instantiation", Cor 4.6].
   - pk = two matrices A0, A1 ∈ Z_q^{n×m}, so |pk| = 2nm⌈log q⌉ = poly(λ, log N). sk = (β, r) with r ∈ {0,1}^m [READ §4 Parameter instantiation].
   - No slot/index dependence. Users are placed on an L×L grid at encryption time [READ Constr 4.3].
4. **Sizes.** Only asymptotics, no concrete parameters: |ct| = √K·poly(λ, log N) [READ Thm 1.1, Cor 4.6]. The exact formula is given [READ §4]:
   `|ct| = L + 2[ n(ℓm+m)⌈log q⌉ + L(m+ℓm+1)⌈log q⌉ + L·m²⌈log(B+2m)⌉ ]`
   with m = 4n⌈log q⌉, W = ⌈2m²√N log N⌉ + m, B ≥ 8Nm²W, q = Θ(√λ·m²·σ·B).
   - The killer is the L·m² term: each column preimage V_j ∈ Z^{m×m} sits in the ciphertext. I plugged in these formulas with σ = 8 and the 4N bound from Remark 3.17 [RAN].
     - n = 128 (insecure floor): K = 100 → L = 16, m ≈ 6.6·10^4, each V_j ≈ 46 GB, ct ≈ 1.5 TB. K = 2000 → L = 64, ct ≈ 7 TB.
     - n ≈ 37·log q (my 128-bit rule of thumb, [INFERRED]): log q ≈ 164–172, m ≈ 4·10^6, each V_j ≈ 200–280 TB, ct ≈ 7 PB (K = 100) and 36 PB (K = 2000).
   - So yes, the comparison is possible from what is written. It loses to 112 kB / 2.24 MB by 7–10 orders of magnitude, even before the 1-of-n mismatch [RAN, using READ formulas].
5. **Decryption.** A user decrypts alone with r, using Open on the column's public keys [READ Constr 3.1 Decrypt].
   - One-time per-slot keys with public sk release are syntactically fine: pk is a fresh matrix pair and sk a bit plus a binary vector, derivable from a seed [INFERRED].
   - But the policy is 1-of-K, so the first release opens the slot. Threshold needs the compositions above, which are exponential.
   - Per-slot key registration is 2nm log q bits per member per slot. At n = 6000 that is roughly 2·6000·4·10^6·164 bits ≈ 1 TB [INFERRED from READ sizes].
6. **Verdict.** It is a big theoretical result (first BE from plain LWE, setup-free, adaptive). It does not touch (3) for us: the policy is wrong (1-of-n) and the concrete ciphertext is terabytes-to-petabytes.

## 2024/1417 — Champion–Wu, DBE from Lattices

1. **Security notion.** Selective. The adversary names S* before pp; all keys in S* are honestly generated; no corruption queries at all [READ Def 2.8 "Selective security", Thm 3.5].
   - The scheme has IsValid(pp, i, pk_i), and correctness is stated for keys passing IsValid [READ Def 2.8]. The security game has no adversarial keys.
2. **Assumption.** ℓ-succinct LWE with ℓ ≥ N·O(λ log N) and polynomial modulus [READ Cor 3.18]. Falsifiable but non-standard: implied by public-coin evasive LWE plus LWE [READ §1 "On the ℓ-succinct LWE assumption"]. Plausibly PQ.
3. **Setup.** Structured, trusted CRS of size N²·poly(λ, log N) [READ Thm 1.1, Table 1 "TP ✗"].
   - pk size O(Nλ log² N): W plus N−1 cross-terms. KeyGen is index-dependent: KeyGen(pp, i) [READ §3 Parameter instantiation, Def 2.8].
4. **Sizes.** ct = 2m+1 elements of Z_q, i.e. O(λ log² N), with m = O(n log q), n = λ and q = N³·poly [READ §3 Parameter instantiation].
   - No concrete numbers are given, and no concrete-security estimate exists for ℓ-succinct LWE. Naively, n = 512–1024 and log q ≈ 60–73 give ct ≈ 1.4–4 MB and pk ≈ 0.4–6 GB per user [RAN, INFERRED security].
   - This is for a 1-of-n policy, so it is not comparable to our t-of-n.
5. **Decryption.** A user decrypts alone with sk = y_i plus cross-terms from others' pks [READ Remark 3.19].
   - Per-slot one-time keys would mean an N-long pk and a trusted N² CRS per epoch. The CRS is reusable, but pk is per slot and per member: gigabytes [INFERRED].
   - Release gives 1-of-n. There is no rogue-key security.
6. **Verdict.** It does not help: wrong policy, trusted quadratic CRS, selective security, no rogue keys.

## 2026/792 — Goyal–Yadugiri, Equivocal BE (adaptive optimal DBE)

1. **Security notion.** Adaptive DBE with honest-only keys. The adversary does KGen(i) and Corr(i) queries, and the challenge S must be all KGen'd and uncorrupted [READ Def 3.8].
   - Proven via semi-static (Def 3.9) plus the Gentry–Waters/KMW compiler in the ROM (Thm 3.10), or HWW25 in the standard model (Thm 3.11) [READ Cor 5.4, 8.5, 9.6].
   - No malicious keys in S. KGen(i) is indexed (bounded, non-flexible) [READ §5 "Comparison to prior works"].
2. **Assumption.** 2m²-decomposed LWE (polynomial modulus) plus ROM (Cor 5.4). The standard-model versions add LWE (Cor 8.5) or a new "1-key LWE" (Cor 9.6) [READ]. Decomposed LWE is falsifiable but non-standard [READ 1609 §1.1 describing it].
3. **Setup.** Transparent (public-coin). |crs| = poly in the ROM, N in Cor 9.6, N² in Cor 8.5 [READ Table 1, Cors].
   - pk_i = (i, t_i ∈ Z_q^n). sk = r ∈ {±1}^{4m^5} [READ Constr 5.1 Compactness].
4. **Sizes.** ct = (4m^5 + m + 1)⌈log q⌉ + 2λ bits, with q > O(σχm^13 log q log N) [READ Constr 5.1, Parameters].
   - Plugging in [RAN]: log q ≈ 343, m ≈ 1.75·10^7, ct ≈ 10^38 B. With n = 128 forced, ct ≈ 10^28 B.
   - "Optimal" here means poly(λ, log N), and that polynomial is about m^5.
5. **Decryption.** A user decrypts alone. Per-slot release again means 1-of-n.
6. **Verdict.** Does not help.

## 2026/1464 — Champion–Wu, Optimal DMPE for DNFs

1. **Security notion.** Static (Def 2.14). Policy and key placement are chosen adaptively, rogue keys are allowed ("the adversary can still choose public keys itself"), hint queries on other ciphertexts are allowed. No corruption queries, and no hint (partial decryption) queries on the challenge ciphertext [READ Def 2.13, Def 2.14; Table 1 "RKA ✓", "static corruption model"].
   - Important side result: a selective scheme in the AGY26 (= 1547) style is "trivially broken under a rogue-key attack" [READ §1.1 ¶"Distributed monotone-policy encryption for DNFs in the plain model", Constr B.2 / Cor B.14]. That is a direct warning about 1547's threshold model.
2. **Assumption.** Decomposed LWE with a *sub-exponential* modulus-to-noise ratio, plus ROM, plus a simulation-sound extractable NIZK. Parameters: n = (λ log N)^{1/ε}·polylog, q = 2^λ·poly [READ §3 "Parameter instantiation", Cor 3.19].
   - The plain-model k-DNF variant gives k·L^{1/2} ciphertexts (Cor 4.4).
   - The DBE corollary is |S|^{2/3}, adaptive, plain model, polynomial modulus [READ Cor 5.11].
3. **Setup.** Transparent. |pp|, |pk|, |ct| are poly(λ) [READ Cor 3.19]. pk = T = BY ∈ Z_q^{n×m}, sk = Y ∈ {0,1}^{4m^5×m} [READ Constr 3.1 KeyGen]. No index dependence.
4. **Sizes.** c1 ∈ Z_q^{4m^5} plus a NIZK [READ Constr 3.1 Encrypt]. With a sub-exponential q this is far larger than the 10^38 B estimate for 792 [INFERRED]. No concrete numbers given.
5. **Decryption.** Partial decryption is per ciphertext: GetHint = c1ᵀY_i + noise, after NIZK verification [READ Constr 3.1 GetHint].
   - Releasing Y_i instead is functionally equivalent for decryption. Anyone can compute c1ᵀY_i; the smudging noise is only for security [INFERRED].
   - But it is exactly the "corruption" that static security forbids.
   - Threshold only via DNF, which means exponentially many clauses (see the notation section); the paper says constant thresholds only [READ §1.1].
6. **Verdict.** Does not help. Most relevant takeaways: rogue-key-safe static security is achievable for DNFs, and selective models miss rogue keys.

## 2026/1609 — Goyal–Yadugiri, DPE with stronger (static) security, DNF + threshold   [PRIORITY]

1. **Security notion.** Static (Def 4.2, from DJWW26). The adversary sees the CRS, gets honest pks, supplies malicious pks, and asks partial decryptions of chosen ciphertexts. It then picks the policy and the honest/malicious placement.
   - It may never corrupt an honest key, and may not query honest partial decryptions of ct* after the challenge [READ Def 4.2; §1 "The static model"].
   - Admissibility: the corrupted/malicious set does not satisfy P [READ Def 4.1].
   - Rogue keys: yes, allowed.
   - Post-challenge sk of honest users: no. "Post-challenge corruption of an honest challenge key stays outside the model, so full adaptive security for policies beyond set membership remains open" [READ §1.1]. Their explanation of why Gentry–Waters fails beyond 1-of-N is in [READ §2.1, last ¶].
   - Note the stronger restriction: even a *single* honest partial decryption of ct* after the challenge is disallowed, not just t of them [READ Def 4.2].
2. **Assumption.**
   - DNF: 2m²-decomposed LWE with sub-exponential modulus (n = λ^{Θ(1/ε)}, q = poly(n, 2^λ)), plus ROM, plus a simulation-sound extractable NIZK from LWE [READ §5 Parameters, Thm 3.8, Cor 5.4].
   - Threshold: 2m²-decomposed LWE plus ROM (Cor 6.8). With a CRS, succinct LWE gives τ² [READ Remark 6.4, Informal Thm 2].
   - Both are falsifiable but non-standard.
3. **Setup.** Public-coin, so transparent; it can be RO-derived [READ §5 Compactness "crs is public-coin"].
   - DNF: pk = T = BR ∈ Z_q^{n×m}, sk = R ∈ {±1}^{4m^5×m}, |sk| = 4m^6 [READ Constr 5.1, Compactness].
   - Threshold (§6.2): pk_i = T_i ∈ Z_q^{n×N}, sk ∈ {±1}^{4m^5×N}, so key size grows with N. §6.6 shortens this to (BR, seed) via an RO H_pk [READ Constr 6.3, §6.6]. §6.6's security is asserted, not proven: "It is easy to formally verify … which we omit".
   - A slot/position is assigned by an RO-sampled permutation Π of [N] [READ Constr 6.3 PreProcess step 3].
4. **Sizes.** Asymptotics only. Table 1 / Informal Thm 2: threshold ct = τ^6·poly(λ, log N), pk = τ²·poly, τ = min(t², N−t). Exact: |ct| = (4m^5 + m + 1)⌈log q⌉ + (n + 4m^5)⌈log q⌉ + poly = O(n^5 log^6 q) [READ Constr 6.3 Compactness].
   - Correctness needs q > 4p·O(N·α·β·χ·χ̃·σ·σ̃·m^6·log q), with α = β = N^{min(t²/2, N−t)} [READ Constr 6.3 Parameters, Thm 6.2].
   - The paper states the threshold result is sublinear only for "τ = o(N^{1/12}) or τ = N − o(N^{1/6})" [READ Cor 6.8, Compactness], or τ = o(N^{1/4}) / N − o(N^{1/2}) with succinct LWE [READ Remark 6.4].
   - Our t = 2N/3 is outside both ranges: τ = N/3, so ct grows like N^6 (N² with a CRS), worse than our linear ciphertext [INFERRED, directly from READ bounds].
   - Numbers [RAN]: log α = 33·log2(100) ≈ 219 bits at n = 100, and 666·log2(2000) ≈ 7,300 bits at n = 2000. log q is at least that (≥ 2× here, because α·β both appear). With the m^5 vector, ct ≥ 10^38 B and 10^50 B. Even the succinct-LWE O(m log q) variant gives ≥ 1.1 GB and ≥ 2.2 TB (using the 1547 bound, which has only one α factor; 1609's two factors make it larger). Versus 112 kB / 2.24 MB.
   - So yes, the estimate is possible from what is written, and it is decisively negative.
5. **Decryption.** Partial decryptions, ciphertext-dependent and NIZK-gated: dsh = c1ᵀR + smudge [READ Constr 6.3 PartDec]. Recon is public, given t shares, the public coins and the pks [READ Constr 6.3 Recon].
   - Per-slot one-time keys with public release of R: functionally fine, since anyone holding R computes c1ᵀR [INFERRED].
   - Security breaks: releasing R is a Corr query, which static security excludes outright.
   - Two cases where release could be modelled as "malicious keys the adversary knows":
     - If the set of released-below-threshold members were fixed *before* the ciphertext is made, the adversary could have generated those keys itself.
     - Our release happens after ciphertexts exist, and which honest members release can depend on adversarially influenced network views. That is post-challenge adaptive corruption, the open case [INFERRED].
   - Cost: per-slot registration of pk = BR (n log q bits; tens of kB to MB even at small τ). R is huge, though it can be PRG-derived from a seed. PreProcess/commit is O(N) per encryption.
   - It has no non-inclusion advantage under release: a released R opens every ciphertext to that slot, so negative result (2) persists.
6. **Verdict.** No. Missing: (i) a modulus independent of N−t (an LSSS with poly(λ, log N) α, β, which the authors flag as open in Remark 6.5); (ii) adaptive corruption of honest keys; (iii) any concrete parameterization.

## 2026/1547 — Afshar–Goyal–Yadugiri, Silent distributed crypto for DNFs and threshold   [PRIORITY]

1. **Security notion.** Selective (Def 6.1). The adversary declares (N, A, S, C) before crs. All keys in S are honestly generated by KGen(i). The adversary receives {sk_j}_{j∈C} for C ∉ A, plus crs, the pks, aux and ct [READ Def 6.1].
   - Below-threshold release of *honest* sks is therefore covered, but only for a corruption set fixed in advance.
   - No rogue keys: 1464 shows this model misses rogue-key attacks [READ 1464 §1.1].
   - No partial-decryption oracle.
   - "All our DPE and SFHE constructions satisfy selective security. … adaptively-secure DPE with compactness, even for t = 1, is an important open problem" [READ §1.1].
2. **Assumption.** 2m²-decomposed LWE plus ROM, sub-exponential modulus convention q/B = 2^{Õ(n^ε)} [READ §6.2 "Lattice parameter convention", Thm 6.7]. With a CRS: ℓ-succinct LWE [READ Remark 6.6].
   - Their *centralized* TFHE (Informal Thm 5, §8) is from plain LWE but has a dealer, so it is not silent.
3. **Setup.** Public-coin GSetup, can be RO-derived, "fully silent" [READ Remark 6.5].
   - KGen(i) is indexed: pk = (i, t_i = B r_i ∈ Z_q^n), sk = r_i ∈ {±1}^{4m^5} [READ Constr 6.3].
   - Sizes are O†(τ³) for pk and O†(τ^15) for sk [READ Constr 6.3 Compactness].
4. **Sizes.** ct = O†(τ^16), "sublinear … whenever τ = o(|S|^{1/16})" [READ Constr 6.3 Compactness, Informal Thm 1]. With a CRS / succinct LWE: ct = O†(τ⁴), sublinear iff τ = o(N^{1/4}) [READ Remark 6.6].
   - Correctness needs log q = O†(τ) [READ §6.2], with χ′ > λ^{ω(1)}·p·max{α,β}·N·σσ_er χ m^14 log q log N [READ §6.2 Parameters].
   - Numbers [RAN, my security rule INFERRED]:
     - n = 100, t = 67: log q ≈ 620, LWE dim ≈ 2.3·10^4, m ≈ 1.4·10^7. Succinct-LWE ct ≥ m log q ≈ 1.1 GB; decomposed-LWE ct ≥ 4m^5 log q ≈ 10^38 B.
     - n = 2000, t = 1334: log q ≈ 7,800, LWE dim ≈ 2.9·10^5, ct ≥ 2.2 TB (succinct) and 10^50 B (decomposed).
   - These are lower bounds: constant factors set to 1, and the c2 and NIZK-free parts ignored.
5. **Decryption.** Partial decryptions: dsh_j = c̃_{e} − c1ᵀr_j + p·e′ with super-polynomial smudging e′. PreProcess can hand out per-user hints [READ Constr 6.3 PartDec, Remark 6.4].
   - Releasing r_j instead is functionally fine [INFERRED], and it is the one model here where releasing up to t−1 honest sks is in the proof, though only selectively [READ Def 6.1].
   - What breaks:
     - Rogue keys are unprotected.
     - The corruption set must be fixed before setup.
     - KGen is indexed, so a per-slot key equals a per-(member, slot) index.
     - Per-slot pk = B r_i needs computing B r_i with r_i of length 4m^5, which is infeasible at any real m [INFERRED].
6. **Verdict.** No. Missing: a modulus independent of N−t (the scaled-LSSS α, β), rogue-key and adaptive security, and any concrete parameters.

## 2025/1600 — Sahai–Saha–Sarkar–Mandal (abstract only; withdrawn 2025-10-06)
It claims [abstract only, not READ] adaptive "optimal" DBE from poly(λ, log N)-succinct LWE: semi-static in the plain model, adaptive in the ROM. That is 1-of-n only, so irrelevant to (3) even if it were correct. The parent says to skip it.

---

## Cross-cutting answer to item 6

Negative result (3) stays. What a remedy would need, and what is missing in this literature:
1. **The right policy.** t-of-n at t ≈ 2n/3. The threshold schemes (1609, 1547) are compact only for t ≲ N^{1/12–1/16} or N−t ≲ N^{1/6}, because log q must absorb the scaled-LSSS coefficients, N^{min(t²/2, N−t)} [READ 1609 Thm 6.2, Remark 6.5; 1547 §6.2]. Their t ≈ 2N/3 case is asymptotically *worse* than linear. DBE (3383, 1417, 792, 1464 Cor 5.11) is 1-of-n. DNF schemes need C(n,t) clauses in encryption time.
2. **The right corruption model.** Our release is post-challenge, adaptive exposure of honest sks below threshold, with rogue keys. Selective (1547) misses rogue keys and adaptivity. Static (1609, 1464) has rogue keys but no honest-key corruption at all. Adaptive with corruptions exists only for 1-of-n (3383, 792), where it is trivial to state.
3. **Concrete size.** Every decomposed-LWE construction carries c1 ∈ Z_q^{4m^5}, about 10^28 B even at n = 128 [RAN]. The plain-LWE BE carries L matrices of size m×m, about 1.5 TB at n = 128 [RAN]. No paper gives a concrete instantiation.
4. **Ciphertext independence.** All threshold schemes here are partial-decryption schemes: PartDec needs ct and verifies a NIZK in 1609/1464. Swapping in sk release works for correctness, but then the security proofs apply only where corruption of those keys is in the model (selectively, in 1547). And (2), non-inclusion privacy, is lost exactly as in our construction.

---

## What I did not read
- 2025/1600 full text (withdrawn; abstract only).
- Proofs: 3383 Appendix A (rejection-sampling proof of Thm 4.5) and §3 hybrids beyond Lemma 3.7. 1609 §5.2 / §6.4–6.5 hybrid proofs and Appendices A–B (explainable shuffler, EqMCOM details). 1547 §6.3 proof, §7 (SFHE), §8 (centralized TFHE from LWE, Cor 8.17), §9 (fuzzy IBE), §2.5 related work. 1464 §3 proof (Lemmas 3.4–3.18), §4 k-DNF construction details, §5 re-balanced GW compiler proof, Appendix B (selective plain-model scheme and its rogue-key break). 792 §§6–9 (PPS constructions, 1-key LWE assumption) and the appendices. 1417 §4 (structured ⇔ succinct LWE) and the §3 hybrids.
- I did not verify the EqMCOM/MCOM norm bounds (m^{9/2}, m^{15/2}) myself. I used the papers' stated correctness inequalities.
- The 128-bit LWE dimension rule (n ≈ 37·log q, HE-standard-style) is from memory, not from a paper read here. The concrete estimates are lower bounds built on it. The n = 128 "floor" numbers do not depend on it.
- Script used for the estimates: <scratch> I first wrote it into the L17-remedies dir by mistake, then moved it out, so that dir now holds only this notes file from me.
