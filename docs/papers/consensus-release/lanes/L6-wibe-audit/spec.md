# Specification: threshold slot-key encryption (TSKE) for release on consensus

L6, 20 December 2026. This is a specification for the paper, not code. It does not depend on the workshop code and needs no citation to it. Tags as in `audit.md`: [READ], [CLAIMED], [INFERRED]. Numbers come from `scripts/inst.py`, `scripts/inst2.py`, `scripts/inst3.py` and `scripts/est.py`.

## 0. What to rebuild, and what not

- **DRGWIBE1: do not rebuild.**
  - It is threshold Regev with a policy check at each seat (audit C2). Seats see every ciphertext, which is the model the outline rejects.
  - The sound version of its cryptographic core is published: Hwang–Katsumata–Min–Niot–Song, eprint 2026/1585. It gives polynomial q, non-interactive decryption without knowledge of the decryptor set, and CCA via a NIZK, for n ≤ 32 and query budgets Q ≤ 2^60 [READ abstract, Table 2]. The paper should cite it as related work for per-ciphertext threshold decryption.
- **Bounded mode: rebuild its core, not its mechanics.** What is worth keeping:
  - the key of a slot is a *linear* function of a shared secret;
  - so a validator releases its share of that key in one message, without knowing who else releases;
  - a combiner reconstructs the key and anyone can check it.

  What must change:
  - Sharing: Shamir over Z_q instead of integer Vandermonde (audit C1, H3).
  - Identities: enumerate the slots of an epoch, so each slot has its own key column. Cover-free supports over a shared master key (audit H1) become an optional extension with an explicit release bound.
  - Remove the z_E "flooding" (audit M1).
  - Robustness: Reed–Solomon decoding instead of per-share abort keys.
  - Ring: power-of-two cyclotomic with standard parameters.
- **About novelty.** Independent per-slot keys produced by a DKG are the direct approach to the problem. Shutter-style designs use identity-based encryption to avoid running a DKG per epoch. The value of TSKE for the paper is that it is post-quantum and has:
  - one-message release that is oblivious of the other releasers;
  - robustness without NIZKs at release;
  - a polynomial modulus with no flooding;
  - ciphertexts of about 2.7 KiB, independent of n.

  Its cost is one DKG per slot (§7). Construction A avoids that cost by paying n-sized ciphertexts. Any novelty claim about this construction belongs with the L2 lane.

## 1. Setting and notation

- N = 256. R = Z[X]/(X^N + 1), R_q = R/qR, with q prime, q ≡ 1 mod 2N (NTT-friendly) and q > n. ‖·‖ is the coefficient-embedding norm.
- k is the module rank.
- There are n validators with seats 1..n. At most f are Byzantine, n ≥ 3f + 1. Example: n = 100, f = 33.
- d is the Shamir degree. Any d + 1 shares reconstruct, and any d reveal nothing.
- An epoch fixes a finite slot set Σ of size M. Example: Σ = [T] × [O], meaning round r in the epoch and outcome X.
- A slot identity must be fixed before the epoch begins, so it cannot contain the finalizing block hash. Fork binding goes into the release rule instead (§9, O7).
- D_σ is the discrete Gaussian over Z with standard deviation σ, applied coefficient-wise. χ_r is the sender's coin distribution: CBD_2 or D_1, standard deviation σ_r = 1.

## 2. Syntax

- `Setup(1^λ, n, f) → pp`. This fixes (N, q, k, d, σ_d, γ, χ_r, the compression widths), the hash functions H_A, G, H, and a committing AEAD.
- `DKG(pp, epoch) → ({pk_σ}_{σ∈Σ}, {sh_j}_{j∈[n]})`. An n-party protocol. Public output: pk_σ = (ρ_σ, t_σ) for every slot. Private output of seat j: sh_j = (s_σ^(j))_{σ∈Σ}. The proofs treat it as the ideal functionality F_DKG of §3.1.
- `Enc(pk_σ, M) → ct`. Offline; it needs only pk_σ.
- `Rel(sh_j, σ) → z_{j,σ}`. One message. The *protocol* allows it only once σ has finalized (§9). The cryptography does not enforce that rule.
- `Comb(pk_σ, {(j, z_j)}_{j∈J}) → sk_σ or ⊥`. Any J; the releasers need not know J.
- `KeyValid(pk_σ, sk) → {0,1}`. Public.
- `Dec(sk_σ, ct) → M or ⊥`. Public once sk_σ is public.

## 3. Construction

### 3.1 Key generation (functionality F_DKG)

For each slot σ ∈ Σ:
1. Derive the matrix: ρ_σ = H_A("TSKE/A", epoch, σ) and A_σ = ExpandA(ρ_σ) ∈ R_q^{k×k}. Each slot has its own A, so slot instances are independent.
2. Each dealer i in a set V (the dealers that pass verification, |V| ≥ n − f) contributes (s_{i,σ}, e_{i,σ}).
   - An honest dealer samples both from D_{σ_d}^{kN}.
   - A malicious dealer may choose any values with ‖s_{i,σ}‖, ‖e_{i,σ}‖ ≤ β_d := γ·σ_d·√(kN), where γ is the slack of the dealer's norm proof.
   - Contributions are fixed before any public output depending on them is revealed.
3. The slot key is s_σ = Σ_{i∈V} s_{i,σ}, with e_σ defined the same way, and t_σ = A_σ s_σ + e_σ.
4. Seat j receives s_σ^(j) = P_σ(j). Here P_σ ∈ R_q^k[Y] has degree at most d, P_σ(0) = s_σ, and its other coefficients are uniform. This is Shamir sharing mod q, coefficient-wise.
5. Only t_σ is public. The individual dealers' t_{i,σ} are not published.

**Realization (candidate).** The robust DKG of Espitau–Niot–Prest ("Flood and Submerse", eprint 2024/959) has this shape [READ §2, rounds V1–V4]:
- verifiable short secret sharing with Shamir mod q, for T < N/2;
- a shortness proof by random projection Rx + y, hashed into a Merkle tree;
- complaints and exclusion;
- the public key opened from shares by Reed–Solomon decoding, so dealers' individual public keys are never published.

Run one instance per slot. The shortness proofs can be batched across the slots of an epoch.

### 3.2 Encryption (an FO-transformed LPR KEM plus a committing AEAD)

`Enc(pk_σ, M)`:
1. Sample m ← {0,1}^256. Compute (K, coins) = G(m, H(pk_σ), σ).
2. Derive r, e1 ← χ_r^k and e2 ← χ_r from the coins.
3. u = A_σᵀ r + e1 and v = t_σᵀ r + e2 + ⌈q/2⌋·m. Optionally compress: u to d_u bits, v to d_v bits.
4. c_aead = AEAD_K(M; ad = (epoch, σ, u, v)). Output ct = (σ, u, v, c_aead).

With q = 3329 and k = 3, steps 1–3 are exactly ML-KEM-768 encapsulation to ek = (t̂_σ, ρ_σ). That choice is open; see §9, O3.

### 3.3 Release and combination

- `Rel(sh_j, σ)`: output z_{j,σ} = s_σ^(j) ∈ R_q^k. For attribution, wrap it in a signed vote message that names σ and the finalizing block (§9).
- `Comb(pk_σ, {(j, z_j)})`:
  1. Treat the k·N coefficient positions as k·N Reed–Solomon codewords of length n and degree ≤ d over Z_q. They share their error positions.
  2. Decode them jointly: Berlekamp–Welch or Gao, with one error locator and missing seats as erasures. Let P be the result and sk = P(0), lifted to centered representatives.
  3. If decoding fails or KeyValid(pk_σ, sk) = 0, output ⊥. Otherwise output sk.
- `KeyValid(pk_σ, sk) = 1` iff ‖sk‖ ≤ B_s and ‖t_σ − A_σ sk‖ ≤ B_e, with B_s, B_e from (P2).

### 3.4 Decryption

`Dec(sk, ct)`:
1. m' = Decode_1bit(v − skᵀ u).
2. Recompute (K', coins') = G(m', H(pk_σ), σ). Re-encrypt and compare with (u, v), as FO requires.
3. Open c_aead with K'.

### 3.5 Extension: cover-free supports for identities that cannot be enumerated (optional)

Use this extension only when identities cannot be listed in advance, as with the workshop's arbitrary gate conditions.
- Replace the per-slot keys with a master S ∈ R^{k×m} (one DKG per column) and public B = A S + E.
- Map identities with a deterministic cover-free map φ: ID → {0,1}^m of weight w. The key of id is S φ(id). Release returns the Shamir shares of S φ(id).
- Construction (Reed–Solomon cover-free family): columns are F_p × F_p, so m = p². The support of id is {(a, g_id(a)) : a ∈ F_p}, where g_id is the polynomial of degree < D whose coefficients encode id.
  - Then w = p, |ID| = p^D, and the family is d_CF-cover-free with d_CF = ⌊(p − 1)/(D − 1)⌋.
  - Two supports meet in at most D − 1 points, so covering one support takes more than d_CF others.
- Cost: m grows quadratically in the release budget per key epoch. That is inherent for cover-free families, which need Θ(d² log |ID| / log d) columns [CLAIMED]. Noise grows as √w (§5).

A variant for structured slots: give each round its own block of ℓ columns. Within a round, assign outcomes distinct weight-⌊ℓ/2⌋ subsets of the block (a Sperner family). This needs ℓ ≈ log2 O + O(log log O) columns per round instead of O. But its security relies on at most one outcome per round ever being released. That holds only while the chain is safe, which is a weaker guarantee than in §4.1, where the adversary may release anything except the challenge.

## 4. Security notions the paper must state and prove

### 4.1 G-SLOT: slot secrecy with release oracle (IND-CPA)

1. The adversary names a corrupted set C with |C| ≤ d. The game runs F_DKG; the adversary fixes its dealers' contributions within the norm bound β_d. It receives {pk_σ}_{σ∈Σ} and {sh_j}_{j∈C}.
2. Oracle `Release(σ)` returns {z_{j,σ}}_{j∉C}, all honest shares of σ. The adversary may query any slots, including several outcomes of one round. This game does not use the consensus rule.
3. Challenge: the adversary picks σ* never released and messages M_0, M_1 of equal length, and receives Enc(pk_{σ*}, M_b). It may keep querying Release on σ ≠ σ* and then outputs b'.
4. Advantage: |Pr[b' = b] − 1/2|.
- **Adaptive-corruption variant:** an oracle `Corrupt(j)` that returns sh_j, with at most d corruptions in total over the game. (This also requires F_DKG to tolerate adaptive corruption; §9, O4.)
- **Erasure rule:** shares of slots that can no longer be released, such as the other outcomes of a finalized round, are erased. Corrupt then returns only shares that still exist.

### 4.2 G-ROB: robust release

Fix any adversary controlling at most f seats, and any slot σ. Suppose every honest seat sends z_{j,σ}, and the corrupted seats send arbitrary values or nothing. Then Comb outputs s_σ.

### 4.3 G-COR: correctness against malicious dealers

Take any output of F_DKG in which the malicious contributions are within β_d, and any message M:
Pr[Dec(Comb(honest shares), Enc(pk_σ, M)) ≠ M] ≤ δ, with δ ≤ 2^−128.

The bound must be worst-case over the adversarial contributions, not averaged over key generation. FO security proofs need it in this form, because here the adversary helps generate the key.

### 4.4 G-NM: non-malleability before release

An adversary who sees the challenge ciphertext to σ* may submit its own ciphertexts to σ*. These are decrypted together with the challenge when σ* is released. The relation between their plaintexts and M_b must not depend on b. That is NM-CPA, and it is what sealed-bid and mempool applications need.

It follows from IND-CCA of the per-slot KEM plus AEAD (FO, in the ROM or QROM) [CLAIMED standard implication]. Binding a ciphertext to its sender, against copying, is the application's job: put the sender's identity in ad and have the sender sign.

### 4.5 G-DKG

F_DKG has to be realized with three properties:
- **Secrecy.** The honest part of s_σ is distributed as D_h, where D_h is the sum of at least n − f independent D_{σ_d} samples, given the adversary's view.
- **Robustness.** Every honest seat ends with shares of one polynomial and with the same t_σ, even with f malicious dealers.
- **Bounded influence.** Each malicious contribution is fixed before t_σ is opened and has norm at most β_d.

### 4.6 Out of scope

Accountability for early release belongs with the L3 lane. A signed release message for an unfinalized slot is evidence against the signer. An unsigned share is not: any d + 1 shares of σ determine every seat's share of σ, so a leaked share can be fabricated by others, as in Boneh–Partap–Rotem.

## 5. Security argument, generic in (R_q, k, d, σ_d, γ)

**Lemma 1 (Shamir privacy).** For any C with |C| ≤ d and any slot σ, the shares {s_σ^(j)}_{j∈C} are uniform on (R_q^k)^C and independent of s_σ. This is standard Shamir privacy over the field Z_q, coefficient by coefficient. No ring inversion and no bound on norms is involved.

**Lemma 2 (slot independence).** Distinct slots use independent dealer samples, independent polynomials and independent A_σ. Releasing σ reveals s_σ, e_σ = t_σ − A_σ s_σ and P_σ. These are functions of slot σ's randomness only.

**Theorem 1 (G-SLOT, static corruption).** Assume F_DKG, MLWE_{k,k,q} with secret and error drawn from D_h, and MLWE_{k+1,k,q} with distribution χ_r. Then for every adversary 𝒜 there are reductions ℬ1, ℬ2 with
Adv^{G-SLOT}(𝒜) ≤ M·( Adv^{MLWE(D_h)}(ℬ1) + Adv^{MLWE(χ_r)}(ℬ2) ).

Proof sketch [INFERRED]:
- H1: guess σ* ∈ Σ, losing a factor M.
- H2: replace the honest part (A_{σ*}, A_{σ*} s_h + e_h) by (A_{σ*}, u) with u uniform. ℬ1 simulates as follows:
  - it extracts the malicious contributions (s_a, e_a) from F_DKG and sets t_{σ*} = u + A_{σ*} s_a + e_a;
  - it samples the corrupted seats' shares of σ* uniformly (Lemma 1);
  - it runs every other slot honestly;
  - it answers Release(σ) for σ ≠ σ* from slots it generated (Lemma 2). Release(σ*) is never asked.
- H3: with t_{σ*} uniform, the pair (A_{σ*}ᵀ r + e1, t_{σ*}ᵀ r + e2) is an MLWE sample with secret r, so it can be replaced by uniform (ℬ2). M_b then enters only through a one-time pad, plus the AEAD under a key hidden by G in the ROM.

**Adaptive corruption.** Answer Corrupt(j) for σ* by sampling a uniform share consistent with the at most d shares already revealed. That is exact by Lemma 1, because no honest share of σ* is ever released. Other slots return their real shares. The bound stays the same, provided F_DKG is adaptively secure.

**Theorem 2 (G-ROB).** Reed–Solomon codes of length n and degree d decode uniquely with e errors and s erasures whenever 2e + s ≤ n − d − 1. The honest seats, at least n − f of them, send correct values. The adversary causes e errors and s erasures with e + s ≤ f, so 2e + s ≤ 2f. Decoding therefore succeeds for every adversary iff
**d ≤ n − 2f − 1.** (R)
At n = 3f + 1 this means d ≤ f, so the secrecy threshold is d + 1 = f + 1. At n = 100: d = 33, so 34 colluders can decrypt early. f + 1 Byzantine validators is also the number that breaks BFT safety, so "no trust beyond the chain's" holds with equality.

To have secrecy against 2f (d = 2f), each share must be verifiable on its own (§9, O2).

**Theorem 3 (G-COR).** The decryption noise is η = ⟨e_σ, r⟩ − ⟨s_σ, e1⟩ + e2 + ε_c, where ε_c is the compression error. For fixed s_σ, e_σ and coins with standard deviation σ_r, each coefficient of η is sub-Gaussian with parameter σ_r·√(‖s_σ‖² + ‖e_σ‖² + 1), since a negacyclic product with a random factor has coefficient variance ‖a‖²σ_b². The worst case over the malicious dealers is that their contributions align, which gives
‖s_σ‖, ‖e_σ‖ ≤ B := √w·(√n·σ_d + f·γ·σ_d)·√(kN)·(1 + o(1)). (B)

A union bound over the N coefficients gives Pr[failure] ≤ δ when
**τ(δ)·σ_r·√(2B² + 1) + ε_c < q/4,** with τ(δ) = √(2 ln(2N/δ)). (C)

Compression adds ε_c ≤ q/2^{d_v+1} for v, and about τ·‖s‖·q/2^{d_u+1}/√3 for u.

**Where reconstruction weights enter (the coordinator's question at t = 67, n = 100):**
- **TSKE (Shamir mod q, exact shares).** They do not enter the noise at all. Combination is exact interpolation mod q, and the noise depends only on the key norm B.
- **Short-share integer sharing with exact division by Δ** (the repaired bounded mode). They enter only through the no-wraparound condition ‖λ‖₁·max_j‖z_j‖∞ < q/2. With integer Vandermonde at (67, 100), ‖λ‖₁ ≥ 2^67 for a single subset and share entries reach about 2^373. That is infeasible [INFERRED, `scripts/vander100.py`].
- **Noisy partial decryption** (DRGWIBE1, threshold Regev). They multiply the flooding noise: the condition is noise + ‖λ‖₁·β_f < q/4. This needs short λ; 2026/1585 uses Shamir over monomials for n ≤ 32. At n = 100 with thresholds (33, 67) I know of no short-λ sharing: SEC/LaTSEC reach a privacy threshold of 6 at n = 60 [READ 2026/2841 Table 6].

**Theorem 4 (cover-free extension, §3.5).** Suppose the released ids Q_rel and the challenge id* satisfy supp φ(id*) ⊄ ∪_{q∈Q_rel} supp φ(q). This always holds when |Q_rel| ≤ d_CF. Then the Theorem 1 argument goes through with the guess of σ* replaced by a guess of a column c* ∈ supp φ(id*) \ ∪ supp φ(q), losing a factor m.
- The released projections Sφ(q) never involve column c*.
- The challenge public key Bφ(id*) = B_{c*} + (columns the reduction generated) is uniform once B_{c*} is.
- Noise: replace B by √w·B in (C).

Without isolation there is no proof. Being outside the span of the released supports is not enough (audit H1).

## 6. Parameter constraints (all of them, in one place)

| | Constraint | n = 100, f = 33 |
|---|---|---|
| P1 robustness | d ≤ n − 2f − 1 | d = 33; secrecy threshold 34 |
| P2 correctness | τ(2^−128)·σ_r·√(2B² + 1) + ε_c < q/4, with B from (B) | τ = 13.78 |
| P3 hardness of keys | MLWE_{k,k,q}(D_h), with D_h of width σ_h = √(n − f)·σ_d; Core-SVP β ≥ 440 (128-bit classical, 0.292β) or ≥ 484 (128-bit quantum, 0.265β) | σ_h = 8.2 at σ_d = 1 |
| P4 hardness of ciphertexts | MLWE_{k+1,k,q}(χ_r), Core-SVP as in P3 | binds first at q ≈ 2^17: forces k = 4 at σ_r = 1 |
| P5 field for Shamir | q prime, q > n, q ≡ 1 mod 2N for the NTT | |
| P6 DKG | σ_d at or above the smoothing parameter of Z (so sums of dealer Gaussians are Gaussian); γ is the proven-norm slack of the shortness proof | γ = 1.5 is a placeholder until the ENP24 slack is computed |
| P7 cover-free (extension only) | released ids per key epoch ≤ d_CF = ⌊(p − 1)/(D − 1)⌋; m = p²; p^D ≥ |ID|; w = p in (C) | |
| P8 FO | δ in P2 is worst-case over malicious contributions | |

## 7. Instantiations over Z_q[X]/(X^256 + 1)

Method: primal uSVP Core-SVP with the GSA "2016 estimate", by hand in `scripts/est.py`. The same script gives β = 623 for Kyber-768, against a published 625. Settings: σ_d = 1, γ = 1.5, n = 100, f = 33, δ = 2^−128. q is the smallest prime ≡ 1 mod 512 that satisfies (C), with v uncompressed. Two hardness conditions bind, and the table reports both:
- β_key: P3, the slot key, with width σ_h = 8.2;
- β_ct: P4, the sender's coins, with width σ_r.

At q ≈ 2^17, **P4 binds first**: the sender's narrow coins are the weak side. Source: `scripts/inst3.py`.

| w | k | σ_r | q | malicious model | β_key | β_ct | min classical / quantum bits | pk_σ = release share | ciphertext (KEM part) |
|---|---|---|---|---|---|---|---|---|---|
| 1 | 3 | 1 | 133121 (2^17.0) | aligned | 671 | 403 | 118 / 107 ✗ | 1.60 KiB | ≈2.1 KiB |
| 1 | 3 | 3 | 394241 (2^18.6) | aligned | 580 | 452 | 132 / 120 ✗ | 1.74 KiB | ≈2.3 KiB |
| **1** | **4** | **1** | **151553 (2^17.2)** | **aligned** | **922** | **573** | **167 / 152** | **2.15 KiB** | **≈2.7 KiB** |
| 1 | 3 | 4 | 310273 (2^18.2) | randomized signs (O3) | 598 | 495 | 145 / 131 | 1.71 KiB | ≈2.3 KiB |
| 32 | 4 | 1 | 844289 (2^19.7) | aligned | 748 | 487 | 142 / 129 | 2.46 KiB | ≈3.1 KiB |

The recommended row is k = 4, q = 151553, σ_r = 1 (CBD_2-like), w = 1 [INFERRED]. It meets 128-bit quantum Core-SVP on both sides, with β_ct = 573 as the binding one.

- **Why q is larger than ML-KEM's 3329.** It is not flooding and it is not reconstruction weights. It is the aligned malicious dealers in (B): 33 dealers of norm 1.5 each can make the key norm about 6 times the honest one. The larger q then forces k = 4, because the sender's coins have to stay hard.
- **The ideal-DKG case.** If the DKG guaranteed CBD_2-like *totals*, ML-KEM-768 itself would work (β = 623 on both sides). With aligned malicious dealers, though, its noise reaches about 3806 against q/4 = 832 (`scripts/inst.py`).
- **Ciphertext sizes.** "≈" because v at 4 bits needs noise below 7q/32, which takes the next prime or so. ρ_σ is derived per slot and is not sent.

**Comparison with Construction A at n = 100** [INFERRED]:

| | TSKE (k = 4) | Construction A |
|---|---|---|
| Ciphertext | ≈2.7 KiB, independent of n | ≈109 KB |
| Public key material per slot | 2.15 KiB | n × 1.2 KB, committed by Merkle root |
| Release per validator per slot | 2.15 KiB | 64 B |
| DKG per slot | at least n² × 2.15 KiB ≈ 21 MB of dealer-to-seat shares, even if the proofs were free (§9, O1) | none |

- Per slot, TSKE costs less than A once a slot carries more than about 200 ciphertexts (≈21 MB / 107 KB). That fits an encrypted mempool, where a block carries many transactions. It does not fit sparse uses such as dead-man switches.
- Every outcome slot that never finalizes is wasted DKG work. Binary outcomes double the cost.

## 8. Can Hint-MLWE or LWE with error leakage replace noise flooding here?

- **For TSKE, neither is needed.**
  - Release reveals exactly the released slot's key and its Shamir polynomial (Lemma 2).
  - Unreleased slots are protected by Lemma 1 (perfect privacy mod q) and plain MLWE.
  - There is no partial computation on a secret that stays secret, so nothing has to be hidden by noise, and q stays polynomial (about 2^17) by construction.
- **Hint-MLWE** (Kim–Lee–Seo–Song, CRYPTO 2023) [READ eprint 2023/623, Thm 1] would be needed for any variant in which a still-secret key leaks noisy linear functions. Examples:
  - per-ciphertext partial decryption (DRGWIBE1);
  - short-share sharing, whose privacy is computational, as in SEC/LaTSEC.

  It requires Gaussian secrets and Gaussian hint noise, under the condition 1/σ² = 2(1/σ1² + B/σ2²). The adaptive version (2026/1585, Thm 1) adds a factor that grows with the number of hints Q. So it replaces superpolynomial flooding with flooding whose width grows as √Q, not with nothing.
- **elLWE** (Döttling–Kolonelos–Lai–Lin–Malavolta–Rahimi, EUROCRYPT 2023) [READ eprint 2023/404, Def. 5, Thm 3] covers leakage eᵀZ + ē on the *error* for an adversarially chosen short Z, under LWE with polynomial modulus, given Gaussian e and ē with a width ratio. It is the right tool where an extraction step leaks a function of the public key's error, as in ALLW's partial trapdoors (their Remark 1). TSKE releases the whole error of the released slot and nothing about any other, so elLWE has no role.

## 9. Open points

- **O1 (main cost): DKG per slot.**
  - Lower bound for any VSS-based DKG: n dealers × n seats × kN·log q bits ≈ 21 MB per slot at n = 100 (k = 4).
  - ENP24's round-1 traffic is about 56·T kB per party per key [READ via L1, Table 2 of 2024/959]. At T = 34 that is about 1.9 MB per party, about 190 MB per slot.
  - To study:
    - batch the shortness proofs across an epoch's slots;
    - derive f of the n shares per dealer from per-pair PRF seeds, leaving (n − f) transmitted shares;
    - deal with a committee of f + 1 dealers, which guarantees one honest dealer. That needs σ_d = σ_h and makes (B) larger: (σ_h + f·γ·σ_h).
- **O2: secrecy against 2f (d = 2f).** Requires each release share to be verifiable, because Reed–Solomon decoding then corrects only f/2 errors. The options:
  - a NIZK per share against hiding commitments to P_σ(j), which costs tens of KB per share;
  - short-share sharing with privacy 2f and reconstruction 2f + 1 at n = 100. No such scheme is known; SEC gives (6, 46) at n = 60.
  - Abort keys over uniform Shamir shares do not work: they are not binding, and publishing A·s^(j) for enough seats reveals A s.
- **O3: ML-KEM compatibility.** Plain FIPS 203 Encaps needs q = 3329 and key totals with CBD_2-like norms. Ways to get there:
  - a DKG that proves a bound on the *total* key, for example an MPC norm check on the shares;
  - combining dealers with ±1 signs from a beacon after they commit. That reduces the aligned term from f·γ to about √f·γ (row 4 of the table) but still not to 3329-compatible norms, and its grinding analysis is open.
- **O4.** Whether ENP24's DKG is proven against adaptive corruption, and in the QROM. Unverified; I read only its overview.
- **O5.** The QROM FO proof with worst-case-key δ (P8). It needs checking for keys that malicious dealers helped generate.
- **O6. Accountability.** Release shares are not evidence that cannot be forged (§4.6). Defer to L3.
- **O7. Binding the slot to its fork.** pk_σ must exist before the round, so σ cannot contain the block hash. The release message must sign (σ, finalized block hash) together with the share. A share for a private fork is then a signed equivocation, as the outline's last open question asks. That is evidence of signing, not of decryption.
- **O8. Erasure.** Honest seats must erase their shares of every slot that can no longer be released: the other outcomes of a finalized round, and expired epochs. Without erasure, later corruption reaches back to ciphertexts aimed at outcomes that never happened. This is the forward-secrecy analogue of G-SLOT's adaptive variant.
- **O9. Estimates.** The numbers above use hand Core-SVP formulas. Before publication, rerun them with the lattice-estimator (Sage) including dual-hybrid, and redo P2 with exact convolution of the actual distributions instead of the sub-Gaussian bound.
