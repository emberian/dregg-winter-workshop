# L6: Audit of the workshop's gated-release schemes (bounded mode and DRGWIBE1)

Audit lane, 20 December 2026. Read-only. Code under audit: `~/dev/dregg-winter-workshop/dsig-v2/crates/dsig-dark-coord/src/sec_gated_release.rs` (6,440 lines; all of the library code read, tests 5192–6440 read in part, see the last section). All line numbers below refer to this file unless another file is named.

Tags: **[READ]** in the code or a paper, at the location given. **[CLAIMED]** a comment or paper says it; not checked. **[INFERRED]** my reasoning or arithmetic; the scripts named are in `scripts/` beside this file.

## Verdict

1. **Neither scheme is sound as written, and the paper should not use either as written.** The fault that matters most is shared by both schemes. The threshold sharing is Shamir over the integers, with randomness about as short as the secret. For it, `t − 1` seats learn the master secret: exactly at (t, N) = (5, 8) and (7, 10), and partly at (2, 3) and (3, 5). I simulated this. The comment at line 168 claims "`< threshold` seats have zero algebraic share span". That is false.
2. **DRGWIBE1 is not identity-based encryption.** Its ciphertext encrypts to the one master key `b_master`. The condition enters only through a hash and through a policy check that each seat runs before decrypting. Seats see and process every ciphertext. That is the per-ciphertext model the paper's outline rules out. Its "Q = ∞" claim has no proof. The flooding noise is uniform and is about 2^15 times the typical secret term (4 to 64 times the worst-case bound). Any statistical-hiding argument is exhausted after 2^6–2^10 queries. A computational argument of the kind Hwang–Katsumata–Min–Niot–Song (eprint 2026/1585) give requires Gaussian noise whose width grows with the number of queries. I did not find a practical key-recovery attack from partial decryptions: least squares needs about 2^50 or more queries at the shipped parameters.
3. **The bounded mode has the right skeleton for the paper's slot release.** A slot key is linear in the master secret. Each validator sends one message and needs no knowledge of the other releasers. Shares are checked against public per-seat keys without NIZKs. But four parts are wrong:
   - its cover-free argument is not implemented (random supports, no bound enforced, the per-seat check sits on the wrong side);
   - its flooding term is vacuous;
   - its integer sharing leaks (point 1);
   - it cannot be set up beyond N = 8 seats (the exact-threshold mode refuses N > 10, and its noise check fails at (7, 10); the ramp mode refuses N > 16).

   `spec.md` rebuilds it as a threshold slot-key table. That uses Shamir sharing mod q with degree f and Reed–Solomon decoding, and needs no flooding, no Hint-MLWE and no NIZK at release.
4. **The lattice-estimate claims hold for the plain MLWE instances.** I reproduced β = 500 (n = 3010, q = p61, U[−4,4]) and β = 316 for CompactEveryday with the standard primal-uSVP Core-SVP method. As a sanity check the same script gives β = 623 for Kyber-768 (published: 625). Note that CompactEveryday is 84 bits quantum, 92 classical, and most tests use it. The estimate is moot while point 1 stands.

## 1. What the two schemes are

### 1.1 Bounded mode ("SecGatedRelease", lines 1–2217)

- **Ring.** R = Z[X]/Φ_71, degree 70, q = p61 = 2^61 − 2^54 + 1. p61 has order 70 mod 71, so R_q = GF(p61^70) is a field [READ `dsig-lattice-pcs/src/ring71.rs:1–10`]. "NTT" in the code means evaluation on a 144-point CRT domain of `(X^128 − 1)(X^16 − C)`, not a ring splitting [READ ring71.rs:16–24].
- **Keys.** A ∈ R_q^{k×k} comes from a seed (k = 43 for Standard128, k = 31 for CompactEveryday). Each dealer i samples S_i, E_i ∈ R^{k×256} with coefficients uniform in [−4, 4] and publishes B_i = A S_i + E_i. The master key is B = Σ B_i = A S + E [READ 1607–1624, 1750–1753].
- **Sharing.** G is an integer matrix. Exact mode: row j = (1, x_j, x_j², …, x_j^{t−1}) with x_j ∈ {1, −1, 2, −2, …}, N ≤ 10 [READ 964–1003, 2225–2228]. Ramp mode: row j = (1, ĝ_j) with ĝ_j ∈ {−2..2}^m̂, N ≤ 16 [READ 2529–2710]. Dealer i sends seat j `S_i·G[j,0] + Σ_r G[j,r]·R_{i,r}`, with R_{i,r} uniform in [−5, 5], and publishes row commitments C_{i,r} = A R_{i,r} + R'_{i,r} [READ 1626–1688]. Seat j checks its package: an exact equality `A·s_share + e_share = G[j,0] B_i + Σ_r G[j,r] C_{i,r}` and an ℓ∞ bound [READ 1849–1865]. Its aggregate share S^(j), E^(j) gives the public abort key ak_j = A S^(j) + E^(j) [READ 1755–1769].
- **Identity map.** id = TurboSHAKE256 of the condition [READ 366–428]. φ(id) ∈ {0,1}^256 has weight 32, chosen by Fisher–Yates from an XOF of (crs_seed, id) [READ 1311–1336]. The header says "Reed-Solomon cover-free selector" (31–33); the code is a pseudorandom subset.
- **Encryption.** It is Dual-Regev to b_id = Δ·B φ(id), where Δ is the clearing scalar: U = Aᵀ R_c + E_u and v = (Δ b_id)ᵀ R_c + e_v + ⌊q/2⌋·key bits. The payload goes under a TurboSHAKE SIV [READ 1932–1988].
- **Release.** Seat i sends z_S = S^(i) φ, unmasked, and z_E = E^(i) φ + p_E, with p_E uniform in [−β_pert, β_pert]. It signs both [READ 2043–2070].
- **Verification.** Check the signature, check ‖z_S‖ and ‖z_E‖, and check ‖A z_S + z_E − ak_i φ‖∞ ≤ β_pert [READ 2076–2127].
- **Combination.** sk_id = Σ λ_j z_S^(j), with λᵀ G_act = (Δ, 0, …, 0). The combiner computes λ, not the releasers [READ 2132–2162, 1028–1065].
- **Decryption.** v − sk_idᵀ U [READ 2165–2204].

### 1.2 DRGWIBE1 (lines 3042–5190)

- **Keys.** The same DKG and sharing with one column: b_master = A s + e ∈ R_q^k, plus abort keys [READ 3881–4155].
- **Encryption.** FO-style, deterministic from m_rand: U = Compress_48(Aᵀ r_c + e_u) and v = Compress_10((Δ b_master)ᵀ r_c + e_v + Encode_4bit(m_rand)). A tag and stream cipher carry the payload. **b_master does not depend on the condition** [READ 4954–4988]. gate_id enters only the FO coin hash (4934–4952), the header hash and the transcript of Π_wf.
- **Π_wf.** An LNP-Lite proof of knowledge of short (r_c, e_eff) with Aᵀ r_c + e_eff = Decompress(U) [READ 5006–5078]. LNP-Lite proves an ℓ2 bound with slack. Per-segment ℓ∞ bounds are checked by the honest prover (lnp_lite.rs:1350–1357) and approximately by the box check on the masked opening [READ lnp_lite.rs header lines 1–70, 1525–1545].
- **Partial decryption.** Seat i checks the witness for the condition, the recipient's eph Merkle path and Π_wf. It refuses a repeated (gate, U) or a repeated claim nullifier, using in-memory state (3554–3593). It then computes d^(i) = ⟨s^(i), Û⟩ + p_dec with p_dec uniform in [−β_pdec, β_pdec]. It encrypts d^(i) under the recipient's one-time ML-KEM-1024 key and signs [READ 4461–4569].
- **Combination.** The recipient unwraps d^(i), computes v̂ − Σ λ_i d^(i), decodes m_rand, re-encrypts to check the FO relation, and checks the tag [READ 4645–4715].
- **Slashing** (4731–4810). The recipient reveals the 64-byte seed of its one-time key and optionally the coins (r_c, e_u). A seat is slashed if its wrapped share does not open, or if ‖d^(i) − ⟨ak_i, r_c⟩‖∞ exceeds the honest worst-case bound.

In plain terms, DRGWIBE1 is threshold Regev public-key encryption. Decryption is gated by a policy check each seat runs, and each partial decryption is wrapped to the recipient. It is not identity-based.

## 2. Findings, ranked

### Critical

**C1. Integer Shamir sharing with short randomness: t − 1 seats recover the master secret.**
- Location: lines 964–1003, 1652–1688 and 2225–2228 (bounded mode); 3936–3946 (DRGWIBE1).
- Claim broken: line 166–169, "every subset of `>= threshold` seats deterministically reconstructs … while `< threshold` seats have zero algebraic share span". Also every secrecy claim downstream of it.
- Attack [INFERRED, simulated in `scripts/shamir_leak.py`]:
  - For each coefficient, the honest part of the shares satisfies f(x_j) = S_h + Σ_{r<t} R_r x_j^r over Z.
  - A coalition T of t − 1 seats interpolates the degree-(t−2) polynomial L through its points. Then S_h = L(0) + R_{t−1}·∏_{j∈T}(−x_j). So S_h is determined modulo ∏|x_j|.
  - The honest dealers' S_h lies in [−4h, 4h]. Once ∏|x_j| > 8h + 1, S_h is unique.
- Results of the simulation, with 20,000 coefficients per configuration and the coalition taking the seats with the largest |x_j|:

| (t, N) | coalition x | modulus | S_h exactly determined | bits left of ≈ log2(8h+1) |
|---|---|---|---|---|
| (2, 3) | {2} | 2 | 0 % | 3.1 of 4.1 |
| (3, 5) | {3, 2} | 6 | 0 % | 2.1 of 4.6 |
| (5, 8) | {±4, ±3} | 144 | 100 % | 0 |
| (7, 10) | {±5, ±4, ±3} | 3600 | 100 % | 0 |

- The same holds for E, coefficient by coefficient. At (5, 8) four corrupt seats therefore hold S and E. They can compute every slot key and every DRGWIBE1 decryption.
- At (2, 3) and (3, 5) the leak reduces the secret's entropy per coefficient by about 1 and 2.6 bits. The MLWE estimate in §1.1 assumes no such leak.
- Ramp mode: the privacy check only tests rank over Q (2615–2636, `matrix_has_full_row_rank`). The paper it cites requires unimodular minors, Col_Z(Ĝ_U) = Z^{|U|}, and warns that otherwise a "modular noise-cancellation attack" exists [READ SEC, eprint 2026/2841, §6.2.1 and Lemma 42 reference, text lines 2475–2490]. Even with unimodular minors, SEC's privacy is computational. It needs Gaussian secrets and randomness of a specific width, through MatrixHint-MLWE [READ 2026/2841 abstract; LaTSEC 2611.30063 lines 421, 707–712]. The code uses bounded uniform values with randomness width 5 against secret width 4.
- Why it matters for the paper: integer sharing with small randomness is never private on its own. Integer sharing needs randomness far wider than the secret, or a computational argument such as SEC's.

**C2. DRGWIBE1 is threshold public-key encryption with seat-side access control, not identity-based encryption.**
- Location: lines 4954–4988 (v uses `b_master` only), 3046–3054 and 4203–4205 (described as witness/identity encryption).
- Claims broken: "Threshold Blind Witness-KEM", and "Offline … encryption … to an arbitrary [GateCondition]".
- Consequence [INFERRED]:
  - Any t seats can decrypt any ciphertext of any condition. The condition binds nothing cryptographically.
  - Π_wf ties the transcript to gate_id. So relabelling a captured ciphertext requires a proof of knowledge of its coins. That makes relabelling hard, provided LNP-Lite is knowledge-sound.
  - Seats must be online for, and see, every ciphertext. That contradicts the outline's model ("validators never see ciphertexts") and its statelessness.
  - It is the per-ciphertext pattern that L3 showed defeats accountability: colluders pass per-ciphertext partials.

### High

**H1. Bounded mode: the cover-free argument is not what the code does, and its check guards the wrong side.**
- Locations: 31–33 (header claims Reed–Solomon), 1311–1336 (random subset), 1460–1497 (per-seat check), 3046 and the test comment near 5868 ("Q ≤ 25").
- What the security argument needs [INFERRED, the Dodis–Katz–Xu–Yung pattern]: every *unreleased* challenge id has a column of its support outside the union of the released supports. Then that column's secrets appear only in MLWE samples.
- What the code does:
  - (a) It checks, per seat, whether a *new* id's support is already covered, and refuses to release it. That protects no unreleased id.
  - (b) It enforces no bound on Q. "25" is the empirical point where refusals become common.
  - (c) The state is in memory (`Mutex<SeatReleaseState>`), is cloned on `Clone`, and is not persisted. Seats that release in different orders refuse different ids.
- Numbers [INFERRED, `scripts/cover.py`]. With random releases, the chance that a fresh id is fully covered (and so permanently unreleasable at that seat) is:
  - Q = 8: 2^−20
  - Q = 16: 1.6 %
  - Q = 25: 31 %
  - Q = 40: 86 %
- Against an adversary who grinds conditions offline (conditions are encryptor-chosen; `required_*_anchor` can be the adversary's own key), the isolated-column argument gives about:
  - 2^135 at Q = 1;
  - 2^75–2^78 at Q = 2;
  - 2^35–2^44 at Q = 4.

  Random 32-of-256 supports are therefore not Q-cover-free at 128 bits for any Q ≥ 2.
- I found no attack on a covered but unspanned id: its key Sφ* is not a linear function of the released Sφ_q. Its security is unproven, not broken.
- The lower bound that matters for any repair: a d-cover-free family over N ids needs Θ(d² log N / log d) columns [CLAIMED, standard result; not re-derived here].

**H2. DRGWIBE1 flooding: "Q = ∞" and "0 bits leaked" have no proof; the noise is uniform and narrow.**
- Locations: 3211–3228 (β_pdec = min(64 × worst-case share noise, headroom/(2‖λ‖₁))), 4490 (uniform p_dec), 3046–3054 and 4331 (claims).
- The noise margin, from `scripts/code_params.py` [INFERRED]:
  - The certified ratio over the worst-case bound is 64 at (2, 3) and (3, 5), 4 at (5, 8) for Standard128 (5 for CompactEveryday), and setup fails at (7, 10).
  - Against the typical size of the secret-dependent term, the ratio is 2^11.6–2^15.4 (`scripts/wibe_leak.py`).
  - A uniform shift has statistical distance about |x|/2β per coefficient, with 70 coefficients per query. Statistical hiding is gone after about 2^10 queries at (2, 3) and about 2^6 at (5, 8).
- What a claimant learns:
  - A claimant who built the ciphertext knows (r_c, e_eff) and learns y = d^(i) − ⟨ak_i, r_c⟩ = ⟨s^(i), e_eff⟩ − ⟨e^(i), r_c⟩ + p_dec. These are integer equations with known coefficients ("LWE without modular reduction").
  - The claimant can choose its own conditions and satisfy them (its own anchor key). The replay guard is per (gate, U) and per claim nullifier, which includes eph_root. So claims are unlimited.
  - Least-squares recovery of one seat's share needs about 2^50 (2^56 to 2^59 at the larger configurations) queries with honest-shaped coefficients [INFERRED, rough]. An estimator that exploits the uniform noise's sharp edges needs fewer: roughly linear in β instead of quadratic. My rough guess is 2^31–2^37 queries; I did not run it.
  - If LNP-Lite's slack lets a cheating prover use coefficients larger than honest ones, the counts fall further. I did not verify LNP-Lite's extraction bounds (lnp_lite.rs header: K ≥ 14‖s‖₂ and an extracted ℓ2 bound about 43 times the honest bound).
- The sound reference for this design is Hwang et al., eprint 2026/1585 [READ abstract, §1, Thm 1 at text line 881, Thm 2–3, Table 2]:
  - Gaussian shares, and Gaussian partial-decryption noise derived from a PRF so that repeated queries give the same noise;
  - security under adaptive Hint-MLWE;
  - noise width growing with √Q (σ_f ≈ 2^35 at Q = 2^32 and about 2^49 at Q = 2^60);
  - Shamir sharing over monomials, which limits it to n ≤ 32 concretely.

  So "Q = ∞" is not reachable this way either. The DRGWIBE1 code has none of these elements.

**H3. Neither scheme reaches n ≈ 100. The integer reconstruction weights explode.**
- Locations: 965 (N ≤ 10), 2540–2550 (N ≤ 16, at most 25,000 subsets enumerated), mlkem.rs `WIBE_EPH_MAX_SEATS` (n ≤ 64).
- [INFERRED, `scripts/code_params.py`, `scripts/vander100.py`]:
  - At (7, 10), bounded-mode setup fails its own noise check: the worst case is 2^7.8 × p/4. DRGWIBE1 setup also fails.
  - At (67, 100), the largest share tail Σ|x_j|^r is 2^373 and one subset's ‖λ‖₁ is 2^67. Both exceed q = 2^61.
- SEC/LaTSEC's everywhere-short sharing does not rescue BFT thresholds either. At n = 60 its privacy threshold is 6 and its empirical reconstruction threshold 46 [READ 2026/2841 Table 6]. The paper needs privacy ≥ f = 33 and reconstruction ≤ 67 at n = 100.

### Medium

**M1. Bounded mode: z_E and its "flooding" hide nothing.**
- Locations: 2064–2067, 2117–2125, comment 39–44.
- [INFERRED] z_S = S^(i)φ is sent unmasked and ak_i is public. Anyone computes E^(i)φ = ak_i φ − A z_S exactly. So p_E protects nothing, and z_E is redundant.
- The check reduces to "‖ak_i φ − A z_S‖ is small", which binds z_S under MSIS. Nothing is lost, because releasing the key is the purpose.
- The answer to hypothesis 1 for this mode: no flooding is needed or achieved. The leakage is exactly the per-seat projections on the released columns. It is harmless only under the column isolation that H1 does not provide.

**M2. DKG: no complaint round, no commit-before-reveal, a single dealer can abort.**
- Locations: 1849–1865, 1871–1876, 4120–4134.
- [INFERRED]
  - A bad package makes `dkg_finalize_seat` return an error for that seat. There is no protocol to exclude the dealer. One dealer can deny shares to up to N − t seats silently, or abort the ceremony.
  - Rogue-key cancellation (B_last = A S' + E' − Σ others) is blocked. Every package must satisfy the MLWE relation with a short opening. Combining t packages with λ gives a short preimage of Δ B_last, which the attacker cannot produce for −Σ others.
  - The last dealer can still grind B_last among valid candidates to bias mpk, by log2(number of tries) bits.
  - Packages are signed (1664–1674), so a seat could publish a bad package as evidence. That is not implemented.

**M3. DRGWIBE1 slashing covers only malformed decryption shares, and it costs the recipient its plaintext.**
- Location: 4731–4810.
- [INFERRED]
  - The claim "can never frame an honest seat" holds for the residual test. The bound share_noise_bound + β_pdec is a deterministic worst case, given ‖r_c‖∞, ‖e_u‖∞ ≤ η (checked at 4787–4788). Changing (r_c, e_u) without changing the compressed U needs a short vector, which is MSIS-hard.
  - The "MalformedBlindedShare" verdict relies on ML-KEM-1024 decapsulating correctly. An honest seat is wrongly convicted with probability about 2^−174.8 per piece of evidence [CLAIMED FIPS 203 δ].
  - For the algebraic check, the recipient must reveal (r_c, e_u). Those determine m_rand and so the plaintext.
  - Nothing here gives evidence of *early* release, which is the outline's accountability.

**M4. Π_wf soundness and the cost of a field.**
- Location: lnp_lite.rs header and ring71.rs:4–8.
- LNP-Lite's soundness uses invertibility in R_q = GF(p61^70): a degree-d identity checked at one challenge errs with probability d/|C| "with no assumption on how the challenge distributes over NTT slots" [READ]. I did not check the proof.

### Low and informational

- **L1. Δ scaling is unnecessary** (1946–1951, 4976). The bounded mode combines unmasked integer shares. Σλ_j z_S^(j) = Δ·Sφ holds exactly over Z when nothing wraps mod q, so dividing by Δ exactly removes Δ from the decryption noise [INFERRED].
- **L2. "Every accepted key decrypts" (46–47, 1234–1241) is plausible.** An accepted cheating z_S' = z_S + d satisfies A d ≈ −f with ‖d‖ and ‖f‖ bounded by the verification bounds. So dᵀU = −fᵀ R_c + dᵀE_u is bounded, and the worst-case formula covers it [INFERRED]. It holds only for configurations whose setup succeeds (N ≤ 8).
- **L3. Domain separation.** gate_id prefixes the variable-length fields with their lengths (397–410); fixed-size fields are concatenated. The DKIM label is `v1` while the others are `v2` (416); this is cosmetic. The eph tree separates leaves from nodes by label (mlkem.rs:1112–1134). The claim nullifier includes eph_root (612–652). So one public witness yields unlimited claims under fresh eph_roots, which H2 uses.
- **L4. Side channels.** Rejection sampling (2747–2766), tag comparison (2195–2202) and key decoding look constant-time with respect to secrets [INFERRED, skimmed]. `Ring71Coeff::inverse` (ring71.rs:309) is variable-time; I did not trace whether it ever touches secrets.
- **L5. Replay and query state is per process and in memory** (3506–3512, 3554–3593). A restart clears it.

## 3. The root's hypotheses

1. **Smudging margin.** Refined.
   - Bounded mode: there is no meaningful smudging, and none is needed (M1). The leakage is exact on the released columns.
   - DRGWIBE1: uniform noise at 4–64 times the worst case, about 2^11–2^15 times the typical term. No statistical bound survives past 2^6–2^10 queries. No bound on queries is enforced. No computational proof exists. I estimate share recovery needs at least about 2^31 queries, possibly 2^50 (H2).
2. **Rogue key / bias.** Partly refuted. Cancellation is blocked by the per-package MLWE relation and norm check. Grinding bias and denial of service remain (M2).
3. **Cover-free bound Q ≤ 25.** Confirmed and worse.
   - No bound is enforced, the family is random, and the check sits on the wrong side (H1).
   - Released shares expose S, E and the sharing randomness exactly on span{φ_q}. That is harmless for an unreleased id only if one of its columns lies outside every released support. The code does not guarantee this, and against grinding it fails from Q ≈ 2–4.
   - The question is moot while C1 lets t − 1 seats read S directly.
4. **Nonstandard parameters.** The numbers hold; the instance is not the real one.
   - My hand estimate with the same methodology as the lattice-estimator's GSA primal uSVP gives β = 500 and β = 316, the code's own values.
   - The plain dual attack is weaker (about 2^167 and 2^106 classical).
   - R_q being a field does not affect these estimates.
   - The estimate ignores the sharing leak (C1), and CompactEveryday is an 84/92-bit profile.
5. **Do releasers need the releaser set?** No, in both schemes. The combiner computes λ (2146, 4665). Releasers send one message.
   - Exact mode: integer Lagrange on the first t of the sorted active set.
   - Ramp mode: an HNF solve, and only "certified" sets reconstruct; the builder enumerates every set of size recon_threshold (2641–2665).

   This is the one property the paper wants and gets. It is kept in `spec.md`.
6. **Other findings.** C2, M2, M3, L1–L5.

## 4. Where the code relies on Φ_71 making R_q a field

- **LNP-Lite (Π_wf, and every OuterLab71 proof).** Soundness is argued by Schwartz–Zippel over a field [READ ring71.rs:4–8]. Over X^256+1 with q ≡ 1 mod 512, R_q splits into 256 (or 128) slots. Proofs then need challenge sets whose pairwise differences are invertible (short-invertible-element sets) or repetition. This is standard but must be redone.
- **Full rank of A.** The share-recovery step in H2 uses A being invertible. Over a split ring a uniform k×k matrix is invertible with probability about ∏_slots(1 − 1/q) and so on; that is still overwhelming for q ≈ 2^17 and k ≥ 2. [INFERRED]
- **Cover-free and span arguments.** These are over Q/Z on 0/1 vectors. They do not need a field.
- **DKG equality checks and abort-key binding.** These are exact equality plus MSIS. They do not need a field.
- **The rebuilt scheme in `spec.md`.** It shares coefficient-wise over Z_q (q prime) and never inverts ring elements. Nothing in it depends on R_q being a field.

## 5. Can Hint-MLWE or LWE with error leakage replace flooding? (short answer; detail in spec.md §8)

- **Release of a slot key** (the bounded mode and the rebuilt scheme): neither is needed. The release *is* the key of the released slot. Under column isolation and perfect Shamir privacy mod q, nothing about an unreleased slot leaks. The modulus stays polynomial (about 2^17) for that reason, not because of a hint lemma.
- **Per-ciphertext partial decryption** (DRGWIBE1): yes in principle. 2026/1585 replaces flooding with adaptive Hint-MLWE, polynomial q and non-interactive decryption without knowing the decryptor set. But it needs Gaussian secrets and noise, it is bounded in Q (q grows with Q), and it needs short Lagrange coefficients (n ≤ 32 concretely). Kim–Lee–Seo–Song Hint-MLWE [READ 2023/623 Thm 1] needs Gaussian secret and hint noise, with the condition 1/σ² = 2(1/σ1² + B/σ2²) relating the MLWE width σ to the secret width σ1 and hint-noise width σ2.
- **LWE with error leakage (elLWE).** Döttling et al. [READ 2023/404 Def. 5, Thm 3] lets an adversary choose a short Z and receive eᵀZ + ē, under LWE with polynomial modulus, given Gaussian e and ē with a width ratio t. That fits leakage on the *error* of a public key, as in ALLW's flooding of trapdoor preimages (their Remark 1). It does not apply to the uniform bounded noise in the workshop code.

## 6. The cold reviewer's question

**"After Q releases, what exactly does the public know about the master secret, and why does that not determine the key of an unreleased slot?"**

**For the workshop bounded mode,** the public knows:
- B = A S + E;
- every abort key A S^(j) + E^(j) and every row commitment A R_r + R'_r;
- for each released id q and each seat i that released: S^(i)φ_q exactly and E^(i)φ_q exactly (the latter as ak_i φ_q − A z_S).

Once t or more seats release an id, the public has S, E and every sharing-randomness matrix restricted to span{φ_1, …, φ_Q} [INFERRED from 2064–2067 and 1755–1769].

An unreleased key S φ* is a linear function of this information exactly when φ* ∈ span_Q(φ_1..φ_Q). That essentially never happens for 32-sparse supports. But "not determined" is not a proof of hiding. The argument that gives one needs a column of supp(φ*) outside ∪supp(φ_q). That column's secrets then appear only in MLWE samples. The code does not ensure it (H1).

Separately, t − 1 corrupt seats can read S itself from their integer shares at (5, 8) and (7, 10) (C1). Against such a coalition the question does not arise: they know everything.

**For the rebuilt scheme in `spec.md`,** the public knows:
- every slot's public key t_σ = A_σ s_σ + e_σ;
- for each released slot σ: s_σ (and so e_σ), plus every seat's Shamir share of s_σ.

Slot secrets are sampled independently. Coalitions of at most d = f seats hold Shamir shares of an unreleased slot that are uniform and independent of its secret. So the view is a function of independent quantities, plus one MLWE sample for each unreleased slot. The key of an unreleased slot stays pseudorandom under MLWE. No hint lemma or flooding is involved.

## 7. What I did not read

- `sec_gated_release.rs` tests: I read 5192–5500, 5810–6140 and skimmed the rest (6140–6440: chosen-U, replay, DKG framing and pqtlsn tests). I did not run any test or build anything, as the brief required.
- `dsig-lattice-pcs/src/lnp_lite.rs`: header and the norm-check sites only. I did not verify LNP-Lite's knowledge soundness or its actual extraction slack. ePrint 2026/1289, which it follows, I did not read.
- `panzk-passkey/src/prf_custody.rs`: I located the DRGWIBE1 eph-tree and DRGRABE1 code (1912 onward) by grep and did not audit it. That includes how the eph seeds are derived and DRGRABE1's own lattice KEM ("β > 850" claim at 2396).
- `dsig-realcrypto/src/mlkem.rs`: only the eph Merkle helpers (1112–1150) and the `validate_ek` site.
- `dreggference-sdk/tests/mesh_release.rs`: I confirmed it imports this module and read nothing else.
- `authmesh_gate.rs`, `pq_adaptor_sig.rs` (the per-seat signature scheme, assumed EUF-CMA), `pq_vdf.rs`: not read.
- Papers:
  - 2026/2841 (SEC): abstract, §6.2 and Tables 4–6 only.
  - LaTSEC: §1, §2.2, §2.4, §4.1 items only.
  - 2026/1585: §1, Thm 1–3, Table 2–3, not the proofs.
  - 2023/623: introduction and Thm 1 statement.
  - 2023/404: §1 overview of elLWE, Def. 5, Thm 3 statement.
  - ENP24 (2024/959): §2 overview and the DKG round structure only.
  - DKXY02 and the cover-free lower bound: from memory, not re-read.
  - Hermine, Boudgoust–Scholl, Micciancio–Suhl, CLW25: not read.
- I did not install the lattice-estimator (it needs Sage). The estimates are by hand with the same Core-SVP formulas (`scripts/est.py`), checked against Kyber-768.

## 8. Files

- `<scratch>` (this file)
- `<scratch>`
- Scripts in `<scratch>`:
  - `code_params.py` recomputes the code's parameter formulas;
  - `shamir_leak.py` simulates C1;
  - `vander100.py` gives the weights at (67, 100);
  - `cover.py` gives the H1 probabilities;
  - `wibe_leak.py` gives the H2 estimates;
  - `est.py` holds the Core-SVP estimates;
  - `inst.py`, `inst2.py` and `inst3.py` hold the spec's instantiation grid (inst3 is the joint key/ciphertext search the recommendation uses).
- Paper text extractions: `…/L6-wibe-audit/papers/` (2026-1585, 2026-2841, 2023-623, 2023-404, 2024-959, boudgoust-scholl).
