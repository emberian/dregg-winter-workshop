# L17 remedies: silent threshold encryption (STE) lane

Papers: HSW25 = 2025/1384 (Hall-Andersen, Simkin, Wagner, "STE with one-shot adaptive security"); CWY = 2026/1716 (Champion, Wu, Yamada, "STE from lattices"); LiSTEn = 2026/3379 (Xuan, Sakzad, Steinfeld, Esgin). I also read the intro of GY = 2026/1609 (Goyal–Yadugiri, the "[31]" PSS-route paper LiSTEn cites).

Yardstick: our ciphertext is n·1,120 B + 166 B. That is 112,166 B at n=100 and 2,240,166 B at n=2000 (the brief says 112,198 / 2,240,198; the 32 B difference does not change anything below). The threshold is t ≈ 2n/3. The adversary may hold up to t−1 slot keys, some of them released after encryption. Rogue keys are allowed, and release is ciphertext-independent.

## Bottom line

- **No paper here removes negative result (3) in our threat model.**
- **HSW25 is the only one that is concretely usable.** Its threat model is also the closest to ours: rogue keys are allowed, no setup is needed, release after encryption is covered (but only as one round), and it is plausibly PQ from ML-KEM alone.
  - It is still the trivial scheme, run on a random hidden subcommittee. The ciphertext is linear in the committee size m, not in n.
  - It saves bytes only if we accept a ramp: privacy against A keys but reconstruction only from R > A releasers, plus a 2^-κ chance per ciphertext of failing privacy or liveness.
  - If we keep our exact semantics (privacy against t−1 keys, opening from t releases), m = n and nothing is saved.
- **The lattice STEs (CWY, LiSTEn, GY) only cover static corruption.** Revealing an honest key after encryption is outside their games.
  - Their ciphertexts get worse than linear (CWY) or astronomically worse (LiSTEn, GY) at t ≈ 2n/3, because their cost grows with t−1 (CWY) or with min(t, n−t+1) ≈ n/3 (LiSTEn).
  - All three rest on decomposed or succinct LWE, not plain LWE.

---

## 1. HSW25 — 2025/1384, one-shot adaptive soft-threshold STE

### 1.1 Security notion
- **Corruption model.** Privacy is (tp, n)-privacy (CCA1) under one-shot adaptive corruptions [READ Def 17, Fig 3 left].
  - The adversary corrupts a set I at the start and may pick arbitrary keys and ids for it (Fig 3 line 5).
  - It may corrupt more parties adaptively through CorO before the challenge.
  - After seeing the challenge ciphertext it names **one** further set S and gets {dk_i}_{i∈S} (lines 8–11).
  - It wins only if the total |Corr| ≤ tp.
  - Robustness (Def 16, Fig 3 right) is the mirror image: reconstruction works if at least tr honest parties remain, even when corrupt parties send malformed shares.
- **Keys revealed after the challenge: yes, one round.**
  - An honest member whose per-slot seed is released below threshold after encryption is exactly the one-shot post-challenge corruption [READ Def 17]. All such releases must count toward the single budget tp.
  - Multi-round adaptive release (show the event to group A, watch, then to group B) is not proved. Remark 3 explains why the proof breaks: once dk_0 is known, the adversary can test whether party 0 is in the committee, and the hybrid to Def 9 can no longer be simulated.
  - The authors conjecture full adaptive security [READ §3.2 "Adaptive Security", Remark 3].
- **Rogue keys: yes, no well-formedness check.** Parties corrupted at the start choose (ek_i, id_i) freely; the only check is that ids are distinct [READ Fig 3 lines 5–6]. The NIKE must be "one-pair malicious-key secure" [READ Def 12].
- **Decryption oracle.** It exists only before the challenge (CCA1) [READ Table 1, Def 17]. This does not matter to us: our authorities never decrypt per ciphertext.
- **Several ciphertexts per slot.** The game has one challenge ciphertext. If the one-shot corruption is chosen after seeing many ciphertexts in a slot, I expect the statistical term to be union-bounded over them. The effective κ would become κ − log2(#ciphertexts per slot) [INFERRED; not proved in the paper].

### 1.2 Assumptions
- **Formal assumptions.** Random oracle; PKE with key indistinguishability (IK-CCA1, Def 9, i.e. anonymity); NIKE with one-pair malicious-key security (Def 12); secret sharing; SKE [READ Theorems 2 and 6, Lemma 1].
- **No iO, no pairings, no generic group model** [READ Table 1].
- **PQ instantiation** [READ §4]:
  - PKE: Kyber512, with key indistinguishability from Maram–Xagawa [MX23].
  - NIKE: GA-HDH of Duman et al. [DHK+22], an isogeny group action with 224 B public keys.
- **What "plausibly PQ" rests on.**
  - The isogeny NIKE, which is only there to speed up decryption. The intro says it is optional [READ §1.1 "Construction"; Table 1 "(+ NIKE)"].
  - The anonymity of Kyber.
  - The formal construction (Fig 4) and Theorems 2 and 6 include the NIKE. A NIKE-free variant, where the dictionary is replaced by a shuffled list and decryption is by trial, is described but not separately proved [READ §1.1, §3.2 "Reducing the Computational Complexity"]. I expect the proof to get simpler without it [INFERRED].
  - Swapping Kyber512 for ML-KEM-768 [INFERRED: MX23 analyses Kyber/ML-KEM's FO structure; I did not read MX23].

### 1.3 Setup and keys
- **No CRS, no setup** [READ Fig 4: Gen(1^λ, id) only].
- **No Nmax or τmax.** The committee size m is fixed by (ε, κ) alone: lg e · 2mε² ≥ κ [READ Theorems 2 and 6, §4].
- **Public key** = PKE ek + NIKE pk: 1,024 B PQ (800 B Kyber512 + 224 B NIKE), or 66 B with elliptic curves [READ Table 2, §4]. With ML-KEM-768 and no NIKE it would be 1,184 B per (user, slot), the same as our construction A [INFERRED].
- **Position independence.** A key does not depend on the user's committee position. The encryptor samples the committee C ⊂ [n] itself [READ Fig 4 Enc line 2]. Only the NIKE key is bound to the user's identifier (NIKE.Gen(1^λ, id)) [READ Def 10, Fig 4].

### 1.4 Concrete sizes
- **The paper's only data points** are t ≤ n/3 (c = 1/2, ε = 1/6: tp = n/3, tr = 2n/3) and t ≤ n/4, with κ = 40 and m ≥ 500 and m ≥ 222 respectively [READ §4].
  - PQ ciphertext: B + 252 + 861·m bytes. For a 1 MB plaintext that is 1.431 MB at n/3 and 1.192 MB at n/4 [READ §4, Table 2].
  - The KEM overhead is therefore about 431 kB at m = 500, **independent of n**, but only when n > m. Committee sampling needs m ≤ n, so at n = 100 the scheme collapses to the trivial one [READ Fig 4 line 2, INFERRED].
- **That data point is not our threat model.** Privacy against only n/3 keys is a much weaker bar than ours: t−1 = 2n/3 − 1 keys, counting released honest seeds.
- **Re-parameterisation for us** [RAN]. Script: <scratch> (and ste_committee_lib.py, same directory).
  - Lemma 1's statistical term is exactly the hypergeometric tail P[|C ∩ Corr| ≥ θm], with C a uniform m-subset independent of Corr [READ §3.4, HResample]. So I used the exact hypergeometric tail instead of the paper's Hoeffding bound; substituting a tighter valid tail is sound [INFERRED].
  - I let the share threshold k float. Entries are ML-KEM-768 sized: 1,196 B per committee member (32 B tag + 32 B pad + 16 B r + 1,088 B ct + 12 B nonce + 16 B), in the §4 layout [INFERRED layout].

**Privacy against A = t−1 keys (our model); R = number of releasers needed to open:**

| n | R (releasers) | κ=40: m, ct, × ours | κ=64: m, ct, × ours |
|---|---|---|---|
| 100 (A=66) | 67 (= t, exact) | m = n, no saving | m = n, no saving |
| 100 | 80 | 87, 104 kB, 0.93× | 87, 104 kB, 0.93× |
| 100 | 90 | 74, 89 kB, 0.79× | 77, 92 kB, 0.82× |
| 100 | 95 | 63, 75 kB, 0.67× | 71, 85 kB, 0.76× |
| 2000 (A=1333) | 1334 (= t) | m = n, no saving | m = n, no saving |
| 2000 | 1500 | 1483, 1.77 MB, 0.79× | 1643, 1.97 MB, 0.88× |
| 2000 | 1600 | 1025, 1.23 MB, 0.55× | 1264, 1.51 MB, 0.68× |
| 2000 | 1700 | 677, 0.81 MB, 0.36× | 909, 1.09 MB, 0.49× |
| 2000 | 1800 | 434, 0.52 MB, 0.23× | 623, 0.75 MB, 0.33× |
| 2000 | 1900 | 264, 0.32 MB, 0.14× | 400, 0.48 MB, 0.21× |

**Keeping R = t (today's liveness) and weakening privacy instead:**

| n | A (keys tolerated) | κ=40 | κ=64 |
|---|---|---|---|
| 100 | 50 | 84, 101 kB, 0.90× | 84, 101 kB, 0.90× |
| 100 | 33 | 67, 80 kB, 0.72× | 67, 80 kB, 0.72× |
| 2000 | 1000 | 914, 1.09 MB, 0.49× | 1159, 1.39 MB, 0.62× |
| 2000 | 666 (the paper's setting) | 343, 0.41 MB, 0.18× | 509, 0.61 MB, 0.27× |

- **At n = 100 nothing here is really statistical** [RAN/INFERRED]. All rows are the deterministic pigeonhole ramp m = n − R + A + 1, which needs no hidden committee and saves only R − A − 1 entries.
- **The paper's Hoeffding rule is far more pessimistic.** For A = 1333, R = 1600, κ = 40 it demands m ≥ 3,112 > n [RAN]. Only the exact tail makes the scheme useful at our sizes.
- **Exponent.** The ciphertext is O(B + λ·κ/ε²) [READ §1.1 "Efficiency"], i.e. Θ(κ/ε²) KEM ciphertexts with ε = (R − A)/(2n). Under our exact threshold ε → 1/(2n) and m → n, so it is linear in n.
  - min(t, n−t+1) plays no role here. The only thing that matters is the gap between adversary keys and releasers.

### 1.5 Decryption shape
- **PartDec is a deterministic function of (dk, id, ctxt)** [READ Def 15, Fig 4]. Publishing a one-time per-(user, slot) dk therefore lets anyone compute that user's partial decryption for every ciphertext in the slot. **Ciphertext-independent per-event release works.**
  - Dec verifies each share against the tag h_j = H(r_j‖s_j), so garbage from corrupt parties is filtered out [READ Fig 4 Dec line 6, §3.2 "Adding Robustness"].
- **Key registration.** Per-slot keys are one ML-KEM key per (user, slot), unchanged from construction A [INFERRED]. If the NIKE is kept, a per-slot NIKE key must also be published and its sk released, or the public must trial-decrypt.
- **Public decryption cost** [INFERRED].
  - Without the NIKE, an opener holding R released dks trial-decapsulates up to R·m entries per ciphertext, e.g. about 1.6 M ML-KEM decaps at n = 2000, R = 1600, m = 1025. That is roughly tens of CPU-seconds per ciphertext; it parallelises.
  - With the isogeny NIKE it is R shared-key derivations instead, but CSIDH-class group actions are slow too.
- **CRS and positions.** No CRS and no position constraint.
- **Releasing sks = corruption.** It is covered for one round after encryption, within the total budget tp [READ Def 17].
- **Alternative if we can argue releases are static.** If below-threshold honest releases cannot be steered toward a given ciphertext's committee, static security is enough. The committee could then be published, removing anonymity and trial decryption [INFERRED from §3.2: anonymity is only needed for adaptivity].
- **Failure probability.** There is a per-ciphertext chance e^{-2mε²} (exact tail in my table) of a liveness failure: R releasers but fewer than k of them in C. **Such a ciphertext is permanently unopenable** [READ Theorem 2, §3.4; consequence INFERRED].
- **Negative result (2) is untouched.** A slot key still opens every ciphertext in the slot.

### 1.6 Verdict on HSW25
- **Partially.** It replaces "linear in n" by "linear in κ/ε²". It is post-quantum from ML-KEM alone (dropping the optional isogeny NIKE), allows rogue keys, needs no setup, and covers one round of release after encryption.
- **For our exact threshold (privacy against t−1, open with t) it gives nothing:** m = n.
- **To gain we must accept all of the following:**
  - a soft threshold: e.g. open only with ≥ 0.8n releasers to get 0.55–0.68× at n = 2000, or ≥ 0.9n to get 0.23–0.33×;
  - a 2^-κ per-ciphertext privacy/liveness failure;
  - a multi-ciphertext union-bound loss;
  - one-shot rather than multi-round release;
  - trial-decryption cost for openers.
- **At n = 100 the gain is at most about 0.7–0.9×** in any sensible setting.

---

## 2. CWY — 2026/1716, STE from lattices via bounded-collusion registered FE

### 2.1 Security notion
- **Static, with corrupted indices fixed at setup.**
  - The adversary commits to C ⊆ [N] at the start of setup and makes no corruption queries in either phase. In the post-challenge phase it may not request hints on ct* [READ Def 4.6; Def 3.3 for the RFE].
  - Corrupt keys are chosen by the adversary in the challenge phase and may depend on honest keys [READ Def 3.3, §1.1 "Security"]. LiSTEn calls this "pre-fixed static" [READ LiSTEn Table 3].
- **Keys revealed after the challenge: not covered.** Neither are any honest-key corruptions [READ Def 4.6].
- **Rogue keys.** Proved semi-maliciously: the adversary must hand over its key-generation randomness [READ Def 3.6]. Full malicious security needs a simulation-extractable NIZK proof of knowledge in every public key [READ Remark 3.7]. **That proof would have to be registered with every per-slot key.**

### 2.2 Assumptions
- Decomposed LWE with a sub-exponential modulus-to-noise ratio, in the random oracle model [READ Theorem 1.1, Cor. 4.13]. The footnote allows quasi-polynomial dLWE plus sub-exponential LWE [READ Theorem 1.1 fn 1].
- Plus an SE-NIZK for NP from lattices [READ Construction 3.11].
- **Decomposed LWE is not plain LWE.** It is a newer falsifiable assumption (AMR25). The authors say that even 1-bounded registered FE implies distributed broadcast encryption, and that getting it from plain LWE "would be a major breakthrough" [READ §1.1]. "Plausibly PQ" rests on dLWE.

### 2.3 Setup and keys
- **CRS:** transparent, uniform, poly(λ, log N) [READ Theorem 1.1].
- **N is fixed at Setup:** Setup(1^λ, N) [READ Def 4.5].
- **Public key:** poly(λ, log N), with pk = P = BK ∈ Z_q^{n×m} [READ Cor. 4.13, Construction 3.11 KeyGen].
- **Rough key size** [INFERRED]. With m = Θ(n log q), n ≥ λ, and log q in the hundreds of bits, a key is on the order of 10^7–10^9 bits **before** the NIZK, with my own parameter guesses.
- **Position dependence.** The key does not depend on position (KeyGen(pp) only). The deterministic Aggregate binds index i to share circuit C_{P,i} and emits a per-index helper key hsk_i [READ Def 4.5, Construction 4.7].

### 2.4 Sizes
- **Asymptotic only; no concrete parameters anywhere** [READ: no table or numbers; Cor. 3.33 parameter paragraph].
- **Per bit.** A **one-bit** message costs Õ(T) + poly(λ, log N) [READ Cor. 4.13]. More precisely, M·⌈log q⌉ + ℓ·poly(λ, d, log N) with M = Õ(Q·ℓ_out), where Q = T−1 [READ Cor. 3.33 paragraph, Cor. 4.12–4.13].
- **The Ω(Q) dependence is inherent** to the simulation-secure RFE route [READ Remark 3.8, the AGVW13 incompressibility argument].
- **With T = t ≈ 2n/3 this is linear in n with large constants.** The paper itself says it is not succinct for T = N − o(N) [READ §1.1 "Ciphertext size"; LiSTEn Table 3(b): CWY Õ(N) + P].
- **Lower-bound estimate of the c′ vector alone** [INFERRED]. Taking M = 2·Q·ℓ_out·D with D = ⌈log2(Q·ℓ_out/2^-40)⌉ + 1 from Cor. 2.10, ℓ_out = ⌈log2 N⌉ share bits, and a generous log q = 64:
  - n = 100: about 46 k Z_q elements, about 0.37 MB **per message bit**;
  - n = 2000: about 1.6 M elements, about 13 MB **per message bit**.
  - A 128-bit key is ×128 unless multi-bit packing is added, which the paper does not do for STE.
  - **Orders of magnitude above 112 kB and 2.24 MB.**

### 2.5 Decryption shape
- **Shape.** Partial decryption is GetHint(sk_i, ct); public Recover then uses hsk_i [READ Def 3.9, Construction 4.7].
- **Functionally, release by sk works:** publishing sk_i lets anyone compute hints [READ Def 3.9 syntax].
- **But it fails our threat model:**
  - Published sks after encryption are honest-key corruptions after the challenge, outside Def 4.6.
  - Corrupted indices must be fixed even before keys exist.
  - Per-slot registration would cost (lattice pk + SE-NIZK) × slots.
  - Aggregation has to be redone per slot over all N keys.

### 2.6 Verdict on CWY
**No.** Its ciphertext grows with t−1 (inherently, Remark 3.8), so at t ≈ 2n/3 it is linear with huge constants and per-bit cost. It is static-only with indices fixed at setup, so it does not cover releases. Rogue keys need a NIZK per key. The assumption is decomposed LWE.

---

## 3. LiSTEn — 2026/3379, lattice STE from programmable secret sharing

### 3.1 Security notion
- **Static (Def 7)** [READ Def 6, Def 7, Theorem 7]:
  - no corruption queries at all, before or after the challenge;
  - no hints on ct* after the challenge;
  - the adversary picks (N, t), the key tuple, and the positions of its own keys in the challenge phase.
- **Keys revealed after the challenge: not covered.**
  - An honest sk revealed **before** encryption could be modelled as an adversary-chosen key, by placing that pk in a malicious slot [INFERRED from Def 6–7].
  - Revealed after encryption is outside the model.
  - The authors say none of the lattice schemes "achieves full adaptive corruption security" [READ §5.5 "Security"].
- **Rogue keys: yes.** The adversary supplies arbitrary pk_i (a matrix T_i); there is no key proof [READ Def 6, Fig 2 KeyGen]. The NIZK sits in the ciphertext (π_ct, checked by HintVfy) [READ Fig 2].

### 3.2 Assumptions
- Decomposed LWE, with ciphertext O(τ_max^{6+5/ϕ}), or ℓ-succinct LWE with a structured CRS, with ciphertext O(τ_max^{2+1/ϕ}) [READ abstract, Cor. 4, §5.4 "ℓ-succinct LWE"].
- Both at modulus-to-noise ratio 2^{O(n^ϕ)}, ϕ close to 1, in the programmable random oracle model [READ abstract, Lemma 4].
- Not plain LWE.

### 3.3 Setup and keys
- **N_max and τ_max are fixed in pp before key generation** [READ §5 "Tmax", abstract]. Supported pairs (N, t) need τ(N, t) = min(t, N−t+1) ≤ τ_max.
- **CRS:** transparent under dLWE; structured, of size poly(τ_max), under ℓ-sLWE [READ §1 contributions; GY abstract].
- **Key sizes** [READ Cor. 4]: |pk| = O(τ_max^{2+2/ϕ}), |sk| = O(τ_max^{6+6/ϕ}), |hint| = O(τ_max^{2+1/ϕ}).
- **Keys are reusable and position-independent:** KeyGen(pp) only; the encryptor fixes positions and runs Expand over all N keys [READ Def 3, Fig 2].

### 3.4 Sizes
- **Asymptotic only, one bit per ciphertext** (µ ∈ {0,1}) [READ Def 3]. No concrete parameter table; Tables 1, 3 and 4 are asymptotic or combinatorial [READ §5.4–5.5].
- **At our thresholds** τ = min(t, n−t+1) is 34 at n = 100 and 667 at n = 2000. The magnified-Shamir branch applies: log β = O(1 + (N−t) log N) [READ eq. 17, Theorem 5].
- **Estimate with every hidden constant set to 1 and ϕ → 1** [INFERRED; this is a lower bound]:
  - b_max = λ + log N + log β is about 354 bits (n = 100) and about 7,445 bits (n = 2000).
  - ℓ_q ≥ b_max, n_lat ≥ b_max, m = 3·n_lat·ℓ_q.
  - ℓ-sLWE ciphertext O(m·ℓ_q): at least about 17 MB per bit (n = 100) and about 150 GB per bit (n = 2000).
  - dLWE ciphertext O(m^5·ℓ_q): above 10^29 bits.
  - Public keys O(n·m·ℓ_q): about 6 GB each already at n = 100.
- **The paper's own succinctness condition** is τ_max^a · P = o(N) with a → 11 (dLWE) or 3 (sLWE) [READ §5.4 "Succinctness range"]. **Our τ ≈ n/3 is the worst case** and is far outside it.

### 3.5 Decryption shape
- **Hints are randomized:** ht_i = c1ᵀ·Y_i + η_i, with smudging noise η_i ← HtSamp [READ Fig 2 GetHint].
- **Release by sk works mechanically, but fails our needs:**
  - Publishing Y_i lets anyone compute c1ᵀ·Y_i for every ciphertext.
  - It is a corruption, and post-challenge corruption is outside Def 7.
  - Per-slot keys at the sizes above are infeasible.

### 3.6 Verdict on LiSTEn
**No.** Polynomial in τ = min(t, n−t+1) ≈ n/3 with exponent 3+ (sLWE) or 11+ (dLWE), so far worse than linear at our threshold. Static only. dLWE or sLWE.

---

## 4. GY — 2026/1609, followed from LiSTEn's "[31]" (intro only)

- **Security:** static security for DPE/STE. Policy and malicious-key placement are chosen adaptively, but honest keys are never corrupted and there are no post-challenge partial-decryption queries on ct* [READ §1 "The static model", abstract].
- **Assumptions:** dLWE, or sLWE for better threshold parameters, in the random oracle model [READ abstract].
- **Ciphertext:** τ⁶·poly(λ), or τ²·poly(λ) with a CRS, where τ = min(t², N−t) [READ abstract, Informal Theorem 2]. For t = 2n/3, τ = n/3, so roughly (n/3)⁶ or (n/3)². **Worse than linear.**
- **Verdict: no**, for the same reasons as LiSTEn.

## 5. Verdict on negative result (3)

**Nothing in this set removes it in our threat model with concrete PQ numbers.**

- **HSW25 is the only candidate with numbers, PQ (ML-KEM), rogue keys, and release after encryption** (one-shot). What it is missing:
  1. **Exact thresholds.** With privacy against t−1 and opening at t, m = n.
  2. **A real gap between adversary keys and releasers.** Savings need R ≥ ~0.8n releasers for 0.55–0.68× at n = 2000, or R ≥ ~0.9n for 0.23–0.33×. At n = 100 the gain is at most about 0.7–0.9×, and that is just the deterministic ramp m = n − R + A + 1.
  3. **Statistical error.** It tolerates a 2^-κ per-ciphertext privacy/liveness error, including permanently unopenable ciphertexts, plus a union-bound loss over ciphertexts per slot.
  4. **Multi-round adaptive release is unproved** (Remark 3).
  5. **Opening cost.** Openers trial-decrypt up to R·m ML-KEM entries unless a (slow, isogeny) PQ NIKE is added.
- **The lattice STEs (CWY, LiSTEn, GY) each fail all three requirements:**
  - **Post-encryption key release:** static only, no corruptions, CWY even fixes indices at setup.
  - **Sublinear at t ≈ 2n/3:** CWY is Ω(t) by Remark 3.8; LiSTEn and GY are poly(n/3) with exponent ≥ 2–3 even under sLWE.
  - **Assumption:** decomposed or succinct LWE, not plain LWE.
- **A structural point from CWY Remark 3.8** [READ, its application to us INFERRED]. Any scheme proved by simulating the corrupt parties' shares pays Ω(#corrupt keys) in ciphertext.
  - Our adversary holds up to t−1 ≈ 2n/3 slot keys, so on that route linear-in-n is essentially forced.
  - Only "ramp + random hidden committee" (HSW25) escapes it, and it escapes only by trading exact thresholds for a gap.

## What I did not read

- **HSW25:** full proofs of Theorems 2 and 6 and Appendix A (Lemma 7). I read the Lemma 1 statement, the core experiment (Fig 5) and the HResample bound. I also did not read MX23 (Kyber anonymity) or DHK+22 (isogeny NIKE), and never checked the ML-KEM-768 substitution against MX23.
- **CWY:** Construction 3.11 in detail, the Theorem 3.12/3.13 proofs, the Fact 4.4 Shamir-from-PRF instantiation, and Appendix A (comparison with ZCHZ24). The constants inside M, log q and the NIZK size are not given numerically, so my MB/bit figures are my own lower-bound guesses.
- **LiSTEn:** §4 secret-sharing proofs (Theorems 2–5, Lemma 2–3 internals), the security hybrids (Lemmas 11–24), and the ℓ-sLWE supplementary construction (Supp. D, Theorem 8). The size estimates set all hidden constants to 1.
- **GY 2026/1609:** only the abstract and intro (§1, through Informal Theorem 2). Not the construction, parameters or proofs.
- **Not opened at all:**
  - AGY 2026/1547 (selective; listed in LiSTEn Table 3), although it is in txt/.
  - CW 2026/318 and 2026/1464 (DNF DPE; 2026-1464.txt is in txt/).
  - AGY 2026/372.
  - GKP+24 (pairing STE, not PQ).
  - WW25 2025/1547 (pairings).
  - Waters–Wu 2026/3383 "Broadcast encryption from plain LWE" (in txt/). It may matter for the plain-LWE question: CWY say STE-type primitives from plain LWE were open. Worth a separate look.
- No web searches. Nothing added to WANTED.md, since every paper I followed was local.
