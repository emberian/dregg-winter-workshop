# L20: cold audit of C1 (pqtr `docs/c1`, `crates/pqtr-c1`)

Auditor: L20 lane, 2026-12-21. Tags: [READ] file:line or paper §/Thm; [RAN] command and result; [INFERRED] my reasoning.
I formed the verdicts below from the artifacts and papers before opening `docs/reports/carbon-c1.md` and `docs/IDEAS.md`. I opened those afterwards only to check the wording of specific claims (§8).
Nothing under `~/dev/pqtr` was modified. All experiments ran on a copy at `L20-c1-audit/ws`, with `CARGO_TARGET_DIR=L20-c1-audit/target`.

## 0. Verdicts

- **Theorem 1 (security of C1-Commit from MLWE + ModNTRU, ROM): broken as stated.**
  - The theorem claims any adversary with |C| ≤ t − 1. The authors' own Attack 3 is a legal adversary in their game at |C| = f + 1, and it recovers the master trapdoor.
  - The proof also needs ≥ t honest share-holders (Hyb_1) and ≥ f + 1 honest DKG dealers (Condition 3). Both fail above |C| = f.
  - Restricted to |C| ≤ f active corruptions, the hybrid skeleton is plausible. Its core idea is sound: sample w_fresh uniformly at Pre time, then sample (p̃0, p1) at Rel time and preimage-sample (x, p3) with an identity trapdoor.
  - Even so restricted, it has unfixed gaps:
    - the game does not model finality certificates;
    - DKG public-key derivation is not robust;
    - the C1-Commit w-fixing step is circular;
    - the "ModNTRU" trapdoor for a k×k H₂ is not the object in the cited sources;
    - MLWE is applied to B̂_full, while encryption uses the bit-dropped B̂.
  - Overall: **holds with fixable gaps only after re-statement.**
- **Theorem 2 (one-message C1′ impossible via ROM meta-reduction to MSIS): broken as stated; fixable to a narrower barrier.**
  - The ε² step is invalid: a simulator that guesses which pre-queried identity will be released makes the product 0.
  - "Any ROM simulator" really means "any simulator that keeps (Â, B̂) uniform".
  - It is a black-box barrier to one proof technique. It is not an impossibility result, and it is not an attack on C1′.
- **Answer to the cold question: no.** See §1.

## 1. The cold question

*Is C1-Commit, as specified and proved, a post-quantum threshold IBE with dealer-free setup and releaser-oblivious post-finality release secure against f static Byzantine validators? If not, what exactly is missing?*

No. What holds:
- offline encryption to arbitrary identity strings from mpk alone;
- one post-finality message per validator that does not depend on who else releases;
- exact Shamir combination;
- no trusted dealer in principle;
- a secrecy argument that is plausible for |C| ≤ f once restated.

What is missing:

1. **A robust, consistent master public key.** (P0-1)
   - As implemented, P_B(0), and hence B̂, is interpolated from the first t broadcast vk_i with no check. One corrupt validator among those t chooses B̂ so that it holds its own Plover trapdoor for mpk, and then decrypts everything with zero honest shares. [RAN]
   - As specified, the fallback is RS decoding at radius ⌊(n − t)/2⌋ = 16 < f = 33. So f validators can either abort the DKG or make P_B ambiguous.
   - ENP24's DKG robustness is stated only for T ≤ N/3. [READ 2024/959 l.421 "robust and secure as long as T ≤ N/3"; Fig. 29 line 4 `T ≤ N/3`]
2. **Guaranteed release against f.** (P0-3) An f-coalition can permanently deny decryption of every finalized identity in two ways:
   - With kernel-preserving release shares. These pass VerParity, and RS corrects only 16 of them.
   - With committed-but-wrong ω shares. ω is not verifiable at all.

   G-ROB assumes w_id = w_true and so assumes the second attack away.
3. **A theorem whose game matches the protocol.** (P0-2)
   - The game must model precommit-once certificates, so that at most one (bh, id, w) is released per pool.
   - The C1-Commit w-fixing must be specified without circularity. The spec is circular (§4.2). One non-circular reading costs a message delay. The other ("w is whatever the certificate's ω's interpolate to") makes w non-unique across certificates, and then an f-coalition can extract Shamir shares of S.
4. **Release that survives Tendermint's commit rule.** (P1) Erase-on-timeout plus Tendermint's "decide on 2f+1 precommits of *any* round" lets an f-coalition with pre-GST scheduling finalize a block whose pool every honest validator has already erased.
5. **The open problem's own requirements.**
   - C1 needs a pre-finality Pre message per validator per proposal: 32 B commitment plus 13.6–19.5 KB ω. The strict EF target is Prep + Rel with no Pre [READ L1 attack.md §1.1].
   - It is not publicly verifiable: G-VER fails, because kernel-preserving shares pass VerParity.
   - The release budget Q is bounded.
   - It needs an online dealing committee for every (height, view).

## 2. Findings, ranked

### P0

**P0-1. DKG master key hijack by one corrupt validator (implementation); non-robust mpk derivation (spec).**
- [READ `crates/pqtr-c1/src/dkg.rs:550-555`]: "Reconstruct P_B(0) … from first t verification shares". It runs `interpolate_subset_at_zero` on `vk_flat_shares[..t]` with no consistency check against the other n − t.
- Attack. Let j < t be corrupt. It waits for the honest vk_i, then sets vk_j += λ_j^{-1}(Â T + T′ − P_B(0)) for its own short (T, T′). The resulting P_B(0) is Â T + T′, so B̂ = βI − (Â T + T′), and j holds the trapdoor (T′, T, I).
- [RAN] `cargo test --release -p pqtr-c1 audit_dkg_single_corrupt_vk_hijacks_master_key` → ok. The test is in `ws/crates/pqtr-c1/src/tests.rs`. It asserts that the interpolated P_B(0) equals the target, that `extract_identity_key_from_trapdoor` with the adversary's (T′, T) passes `key_valid`, and that `decrypt` returns the plaintext.
- Spec [READ `docs/c1/definitions_and_games.md:39`]: "By Reed–Solomon decoding over {vk_i} … unique RS decoding over n points handles ⌊(n−t)/2⌋ errors, or V3S commitment consistency + complaints exclude bad broadcasters".
  - The radius is 16 < 33.
  - V3S Merkle commitments are on shares, not homomorphic, so nothing in the spec checks vk_i.
  - With 33 corrupt broadcasters, the same "34 honest + 33 corrupt = 67" ambiguity as Attack 1 applies to P_B. [INFERRED]
- Theorem 1's game runs the DKG "interactively with A controlling C" [READ defs:123]. Hyb_1 never discusses how B̂ is derived. [READ proof:80-84]
- Fixable:
  - set t = f + 1, which gives RS radius f at n = 3f + 1 and matches ENP24's regime; or
  - add a proof that each vk_i (or each dealer's public contribution Â S_j + S′_j) is consistent with the committed shares. Nothing like this exists in the artifacts.

**P0-2. Theorem 1 is false as stated; the game does not model consensus.**
- Statement: "for any PPT adversary A corrupting |C| ≤ t − 1 parties" [READ proof:63-75; defs:122].
- The game's only release restriction is on id*. "O_Rel *may* be queried by all honest parties on any other identity id ≠ id*" [READ defs:130]. O_Rel requires "a valid finality certificate of ≥ t precommits", but the game has no precommit oracle, so nothing limits how many (bh, id, w) get certificates per pool [READ defs:127].
- Counterexample: the authors' own Attack 3 [READ proof:184-193] at |C| = 2t − n = 34 ≤ 66.
  - It needs two full releases of different ids on one pool, and k such pools. No release ever involves id*.
  - It recovers (S′, S) and decrypts id*.
  - [RAN] their test `mutation_m_fork_k8_master_key_recovery_and_fork2_defense` → ok, so the attack executes.
- Where the proof breaks:
  - Hyb_4 samples an independent w_fresh and independent (p̃0, p1) per released (π, id) [READ proof:105-111]. That is inconsistent with one dealt p per pool once two ids are released on it. The proof silently assumes one release per pool.
  - Hyb_1 extracts corrupt dealers' secrets "from the ≥ n − f ≥ t honest parties' shares" [READ proof:81]. That needs |C| ≤ n − t = f.
  - Condition 3 uses secret width √(f+1)·σ′_s, i.e. ≥ f + 1 honest DKG dealers [READ proof:72].
- Fix: restate for |C| ≤ f, with honest validators precommitting once per pool and precommit implying Pre on the same (bh, id), so that at most one certificate exists per pool. Optionally add a separate passive-coalition statement up to t − 1.
  - Under that restriction I checked the case analysis [INFERRED]. A pool either has exactly one released id (≥ f + 1 honest Pre'd it) or none. Other ids on that pool have ≤ f honest Pre-ers, and C ∪ those ≤ 2f = t − 1, so the virtual-C′ simulation fits exactly.

**P0-3. No guaranteed release against f Byzantine validators.**
- Kernel-preserving release shares pass VerParity [READ `ibe.rs:620-643`; defs:140 note]:
  - (z0 − Âδ1 − H₂δ3, z1 + δ1, z3 + δ3);
  - they need only public data;
  - RS corrects ⌊(n−t)/2⌋ = 16.
- So 33 corrupt validators choose kernel errors and every finalized identity fails to combine. [RAN] Their own test: 17 kernel errors → `TooManyErrors` [READ tests.rs:491-505].
- The headline "tolerating up to e_erase ≤ 33 = f Byzantine validators (full BFT threshold!)" [READ defs:140] holds only if the adversary politely sends non-kernel garbage.
- ω_i has no verification key. A corrupt member of J_pre can commit a wrong ω′_j (the commitment binds it, but it is still wrong).
  - With |J_pre| = t, w is wrong: decryption is dead (Attack 1's consequence without the steering), or honest validators detect nothing.
  - With |J_pre| > t, decoding fails beyond 16 errors, and either the view stalls or different validators decode differently.
  - Their test shows one corrupt member who mis-reveals drops the verified count to t − 1 and "blocks" the precommit [READ tests.rs:398-410]. That is a one-validator veto on w.
- G-ROB fixes "w_id = w_id^true" by hypothesis [READ defs:135].
- L1 already flagged this: "robust only against 16 bad shares at t = 67" [READ L1 attack.md "Result in brief"].
- This is a liveness / guaranteed-output failure, not a secrecy break. For a release scheme it is core.
- Fix: t = f + 1 restores radius f for vk, ω and ζ alike. The secrecy actually provable against active adversaries is |C| ≤ f anyway (P0-2).

### P1

**P1-1. C1-Commit's "zero extra rounds" is circular as specified; the non-circular readings either add a delay or leak S.**
- Spec [READ defs:71]: the Precommit "reveals ω_i … and certifies H(w_id) where w_id is reconstructed from {ω_j}_{j∈J_pre}". The ω_j are revealed in those same Precommits, so validator i cannot know w when it signs.
- Reading (a): validators collect reveals and then sign H(w). This is safe: two H(w) values each need f + 1 honest signers, which is impossible with |C| ≤ f. It costs one more message delay, or a pipeline into height h + 1.
- Reading (b): no H(w) is signed, and w is interpolated from whichever ω's a certificate carries. If |J_pre| > t and some corrupt member committed a wrong ω, two certificates (one with that member, one without) give different w. [INFERRED attack]
  - The adversary shows certificate 1 to f + 1 honest validators and certificate 2 to the other f.
  - It reconstructs z^(1) fully from f + (f + 1) shares.
  - For the f honest validators on certificate 2, it learns z^(1)_i − z^(2)_i = [S]_i·δc0 exactly, with δc0 invertible w.h.p.
  - Two pools with disjoint honest f-sets give 2f honest + f corrupt ≥ t = 2f + 1 shares of S, so S is recovered with |C| = f.
- "Prevote-QC fixes a canonical voter subset J_pre" presumes a leader-aggregated QC. In Tendermint each validator sees its own 2f + 1 prevotes. [INFERRED]

**P1-2. Erase-on-timeout breaks release under Tendermint.**
- Spec: "If view π times out without finalizing, validator i erases and zeroizes st_{i,π} immediately" [READ defs:74]. Code: `timeout_burn_view` [READ bft.rs:89-93].
- Tendermint decides v on PROPOSAL(h, r, v) plus 2f+1 PRECOMMIT(h, r, v) for any round r while decision[h] = nil (arXiv:1807.04938 Alg. 1). L12 cites the same algorithm [READ L12 report §1.3].
- Attack:
  - Honest validators precommit v in round r.
  - The f-coalition withholds its own precommits and delays honest ones (pre-GST), so honest validators time out and erase π(h, r).
  - It then delivers the round-r precommits. Everyone decides v on round r's certificate, but no honest validator can Rel on π(h, r). Ciphertexts to (h, v) never decrypt. [INFERRED]
- Fix: keep all pools of height h until h is decided, release on the deciding round's pool, then erase the rest. Per-pool locking already gives the needed single-use property; erasure on timeout adds nothing for secrecy under static corruption.

**P1-3. Code: finality certificates are unauthenticated; Commit mode does not protect release.**
- `release_on_finality` checks only `cert.signers.len() >= threshold` and `syndrome_digest(w_id) == w_id_digest`. Both are caller-supplied; there are no signatures [READ bft.rs:95-117; FinalityCert bft.rs:47-54]. It never compares w to anything the node computed.
- [RAN] `audit_commit_mode_release_accepts_unauthenticated_steered_cert` → ok.
  - After a Commit-mode Pre has locked the slot, a self-made certificate with w′ = t − β·e₀ makes an honest node release with c0 = (1, 0, …, 0).
  - So the code exhibits Attack 1's steering in "C1-Commit".
  - Combined with different certificates per node, it exhibits the P1-1(b) S-share leak.
- The harness `finalize_identity` computes w centrally [READ bft.rs:165-243]. Nothing models Byzantine prevote or precommit behaviour in Commit mode.

**P1-4. C1-Fork2 is broken by grinding an 8-bit shift.**
- The shift is `keccak("pqtr/c1/fork2-monomial", id)[0] & 255` [READ dkg.rs:172-175]; the spec says γ(id) = X^{h(id) mod d} [READ proof:197]. Two forked outcomes with equal shift collapse K = 2 to K = 1.
- Fork2's adversary model is the fork-capable one (|C| ≥ 34), and that adversary chooses the forked blocks' contents.
- [RAN] `audit_fork2_shift_collision_grinding_recovers_s` → ok. It took 2,491 grinding tries in total over 8 slots ("AUDIT grinding tries over 8 slots: 2491"); Attack 3 then recovers S exactly under `ForkResilientK2`.
- Their Fork2 "defense" test passes vacuously if the K = 1 algorithm errors (`if let Ok(...)`) [READ tests.rs:687]. Fork2 has no proof, only dimension counting.
- Even with a full-width γ, the mask (X^a − X^b)·p1 has canonical-embedding singular values |ζ^{a−b} − 1|, as small as ≈ 2 sin(π/512) ≈ 0.012. The "2 equations, 2 unknowns" argument ignores that the masks are Gaussian. [INFERRED]

**P1-5. The "ModNTRU" trapdoor for a k×k H₂(id) is not in the cited sources.**
- Definition 1 claims TrapGenModNTRU outputs H ∈ R_q^{k×k} with a basis of Λ⊥([I_k | H]) of GS norm 1.17√q, citing "2026/021 Lemma 6, 2025/1958 Def. 9" [READ proof:41-46].
- 2026/021 Lemma 6 is ring NTRU, a = [1 a′] ∈ R_q² [READ 021 l.362-372].
- 2025/1958 Def. 9 is a vector h ∈ R_q^m with trapdoor for [1 | hᵀ] of GS ≤ gs_slack·q^{1/(m+1)}, assumed only for m ∈ {1, 2, 3} [READ 1958 l.676-721].
- A pseudorandom k×k "matrix NTRU" with an efficient 1.17√q trapdoor (solving FG′ − GF′ = qI for k = 8–10) is a further assumption and algorithm. 2026/021 avoided this by using k = 1 over degree 2048. C1 moved to rank k over degree 256.
- So "no new assumption" is not established. The fix needs either a cited matrix-NTRU TrapGen plus its pseudorandomness assumption, or a different identity block. [INFERRED]

**P1-6. V3S at 64 projections is far below ENP24's 128-bit soundness.**
- `v3s_projections: 64` in all presets [READ params.rs]. ENP24 uses R ∈ {0, ±1}^{256×2n} for its 2^{−128} large-norm-detection and 2^{−256} separation bounds [READ 2024/959 §6, Lemmas 2–3].
- With 64 rows and Fiat–Shamir on the Merkle root:
  - the separation bound becomes about 2^{−64} per root, so a malicious dealer can grind an inconsistent sharing past honest checks;
  - large-norm detection at the γ_V3S = 8 slack the parameters budget for is about 2^{−37} (Chernoff on χ²₆₄ ≤ 12.8), so moderately oversized contributions are grindable. [INFERRED]
- Effect: correctness and robustness (the margin is only −0.32 bits), and subset-dependent reconstruction. It is not a direct secrecy break.

**P1-7. K9 "strict Theorem 1 provable" does not meet Theorem 1's own Condition 1.**
- [RAN `est/c1est.py`]:
  - K9 with V3S leakage (σ_deal/σ′ = √2.5): σ0 = 2.05 < 3.10.
  - K9 without V3S leakage: σ0 = 3.24.
  - K10 with V3S leakage: σ0 = 3.24 ≥ 3.10. Only the K10 presets meet the stated conditions.
- The crate's DKG and Prep are V3S-based, so K9 needs "exact-norm dealing", which the crate does not implement.
- All σ0 values assume h_dkg ≥ 34 honest dealers. At the claimed |C| ≤ t − 1 (h_dkg ≥ 1), K10 gives σ0 ≈ 1.6. [RAN arithmetic in `est/c1est.py`]

### P2

- **Wrong lemma for the id* smoothing aside.** [READ proof:105] The proof cites 2026/021 Lemma 2 (a single row [1 a], σ ≥ 2π·2d·q^{1/k+2/dk}) for the k×2k matrix [I_k | Â], with exponent 1/(2k). The correct regularity scale is ≈ q^{1/2}.
  - σ′_p ≈ 2^{39.5} ≫ 2^{30.5}, so the claim is probably true.
  - The step is unnecessary in any case: a pool that is never released contributes no hint, so the simulator can sample the real p.
- **Hyb_2's "virtual C′" is mis-described.** [READ proof:86-91] DKG shares are long-lived, but the honest parties who partially release id* differ per pool, so they cannot all sit in one size-(t−1) set.
  - The step is still fine because each pool's own Shamir masks [p_π]_i hide [S]_i·c0 (C ∪ H_π ≤ t − 1 per pool). [INFERRED]
- **Hyb_6 applies MLWE to [Â | B̂_full | H₂ | t], but encryption uses 2^{ν_b}·B̂.** [READ defs §2.3; proof:124] That matrix is not uniform over R_q, and the reduction cannot absorb δᵀr into e1 (σ_r ≈ 1).
  - The gap is inherited from 2026/021, which only asserts bit-dropping "has absolutely no negative impact on the security analysis" [READ 021 l.1671-1676].
- **"Tightly".** [READ proof:6] The bound carries Q_H₂²·Adv^ModNTRU and multiplies the MLWE terms by Q_H₂ [READ proof:76].
- **CCA is claimed but not proved.** Only G-ID-CPA is bounded.
- **B_hint uses the mean Q·d·M²/12, not a tail bound on max_j Σ|c_i(ζ_j)|².** This is small and fixable.
- **Lemma 1 Item 2 (adaptive, C1-Plain).** The per-coordinate use of 2026/1585 Thm 1 / Lemma 7 is structurally right: (k+ℓ)Q selective hints, and ‖M(c)‖₂ ≤ ‖c‖₁ [READ 1585 Thm 1 proof].
  - The shipped parameters do not satisfy it. With κ ≈ √(2B_1) ≈ 2^{19.5} and Q = 2^{46}, σ0 ≪ η. The doc concedes "+5.8 bits" for C1-Plain.
- **Attack 2 is mis-described.** [READ proof:172-180]
  - With per-party locking, the 34 honest validators that Pre'd id* on p_h cannot Pre id_1. View 1 therefore has only 33 + 33 = 66 < 67 and cannot finalize; the real effect of π = height is a liveness stall.
  - It also reveals nothing secret: after any release on the pool, w^{01} = w_{id1} − H₂(id1)·z3 is public. [INFERRED]
  - The (h, v) fix is right, but for liveness and for the proof's simulation, not for secrecy.
- **Gaussian sampler.** [READ gauss.rs:110-124] The comment claims "two-limb f64 splitting (106-bit high+low precision)"; the code is a single `(p * scale_hi) as u128`, i.e. 53 bits. The tail is effectively truncated near 8.6σ, and the SD is about 2^{−45} per sample, far above the 2^{−128} ε the proofs use (a Rényi argument would be needed).
  - The wide convolution Σ w_j·D_{Z,18} needs σ_base ≥ η(ker lattice of the weight vector) for the non-geometric top weights (w_a, w_b). This is not checked. It is plausible with balanced digits. [INFERRED]
- **Pool burn.** With π = (h, v), Byzantine proposers burn one pool per forced view change. Prep (≈ 1.4–2 MB per validator, ≈ 10 s, per pool [READ carbon-c1.md:14 numbers, not rerun]) must outpace views.
- **VerParity drops releasers who missed Pre.** It needs ω_i, and the code filters out shares without one [READ ibe.rs:700-712]. This cuts into the "releaser-oblivious" robustness.
- **Parameter scripts are absent.** `c1_params.py` and `amber_sec.py`, which the report cites as "[RAN c1_params.py]", are nowhere in the repo or on this machine [RAN find]. The estimator numbers are not reproducible from the artifacts.

## 3. Theorem 1, step by step

- **Game** [READ defs §3.1].
  - The adversary sees Pre shares for id* (allowed; w_{id*} becomes public), partial Rel on id* (≤ t − 1 − |C| per pool), and chooses id* adaptively.
  - Missing:
    - (i) precommit/certificate semantics (P0-2);
    - (ii) the w input to O_Rel is adversary-supplied, which contradicts the C1-Commit non-adaptivity the proof relies on;
    - (iii) a public-verifiability game;
    - (iv) robustness when w is wrong.
- **Hyb_1** (V3S/ENP24).
  - ENP24 Lemma 1 decomposes a hinted Gaussian into a simulator-known part plus an isotropic Gaussian [READ 2024/959 l.733-760]. That does support "p = p_known + p_fresh" and "S = S_known + S_hon". Separate V3S runs for (p0, p1) and p3 keep each block isotropic [READ dkg.rs:671].
  - Needs |C| ≤ f for extraction (P0-2).
  - V3S soundness is weaker than ENP24's at l = 64 (P1-6).
- **Hyb_2** (Shamir simulation). Correct in substance for vk (P_B has uniform higher coefficients a′_l + Â a_l because a′_l is uniform) and for ω and ζ. The description is wrong (P2).
- **Hyb_3** (guess id*, trapdoored H₂). Mirrors 2026/021 Hyb2 [READ 021 l.1364-1374], but the trapdoor object is unsupported for k×k (P1-5).
- **Hyb_4** (decouple w_fresh from the hint masks).
  - This is the new and good idea. Splitting p0 = p̃0 + x (021 Lemma 5) and smoothing x + H₂(id)·p3 over Λ⊥([I | H₂(id)]) with σ′_{p′} ≥ ‖T‖_GS·η makes w_fresh independent of (p̃0, p1) [READ 021 Lemmas 3–5; Hyb4 l.1384-1412].
  - Then c0 = Decomp(t − w − Δw) is independent of the masks. In C1-Commit, Δw is fixed before honest ω are revealed, so u is uniform. [INFERRED: valid if w is uniquely fixed pre-reveal, see P1-1; and needs one release per pool, see P0-2]
- **Hyb_5** (k column hybrids, Hint-MLWE). The column-by-column embedding is correct, and the "crucial invariant" F_id·z̄ = t − Δw holds by construction.
  - The secret width √h_dkg·σ′_s needs h_dkg ≥ f + 1.
  - The σ0 numbers reproduce for K9 and K10 [RAN].
- **Hyb_6.** The bit-dropped-B̂ gap (P2). The FO/AEAD argument is standard.
- **No circular or vacuous step**, beyond the w-fixing circularity in the *protocol* (P1-1). The weak points are the unmodelled consensus and the unsupported trapdoor object.

## 4. Theorem 2

- (⋆) is correct algebra: z0 + Âz1 + (B̂_full − βI)·c0 ≡ w^{01}. It does show why C1′ resists the Theorem 1 technique: w^{01} is committed before id, so two ids released on one Prep give an MSIS solution for [I | Â | B̂ − βI] [READ proof:147-168].
- **The ε² bound is wrong.** Let the simulator, at Prep time, guess which of the pre-queried ids will be released and pre-sample a key for it. Its success over a random choice is ε = 1/2, but Pr[both branches succeed] = 0.
  - A correct meta-reduction pre-queries L ≈ 2/ε ids and rewinds L times.
  - The conclusion (no non-negligible-ε simulator on uniform (Â, B̂)) then survives. [INFERRED]
- **Scope.** It rules out simulators that work with uniform (Â, B̂_full).
  - It does not rule out a proof that programs Â = H_A(ρ_A) with a trapdoor. Releases are then trivially simulatable for any number of ids, and the cost is a non-standard "LWE over a trapdoored matrix" step for the challenge.
  - It gives no attack on C1′.
- "Impossibility of one-message C1′" and "C1's pre-finality syndrome step cannot be removed" are overclaims. "Black-box barrier for uniform-key simulation" is accurate.

## 5. Consensus integration

- **ω on precommits for losing outcomes: harmless.** Under L12's 4-round schedule an f-coalition gets ≥ t ω's for a never-finalized (h, v) on pool π(h, r). That reveals w for a pool that is never released, which is a near-uniform syndrome that enters no hint.
  - L12's leak does not transfer, because ω carries no key material and pools are per (h, round). [INFERRED]
  - It does hurt if certificates for that pool can appear later (P1-2) or if w is not unique (P1-1).
- **"Zero extra rounds": not established** (P1-1).
- **The Attack 2 fix (pool per (height, view)) is sufficient for the proof's simulation under |C| ≤ f, but not for liveness:**
  - erase-on-timeout (P1-2);
  - pool burning (P2);
  - a canonical J_pre requires leader aggregation (P1-1).

## 6. Code vs spec; do the tests test what they claim?

[RAN] `cargo test --release -p pqtr-c1` (the 8-test suite, once): 8 passed, 12.34 s. The log is `test-all.log`. My three audit tests are in `test-audit.log` and `test-audit2.log`: all pass, i.e. all three attacks succeed.

| Test | What it really shows | Would a broken implementation pass? |
|---|---|---|
| `bft_honest_round_and_view_timeout_decoupling` | End-to-end: honest, releaser-oblivious subset, decrypt | Yes, for any Byzantine-handling bug: there are no Byzantine parties in Commit mode |
| `mutation_m_shamir_t_minus_1…` | Interpolating t − 1 points of a degree t − 1 polynomial does not give the secret | Yes: an implementation leaking S via vk or ω passes |
| `mutation_m_v3s_rejects…` | A ×64 oversized secret and one corrupted opening are rejected (n = 7) | Yes, for grinding within ×8–×10, and for l = 64 |
| `mutation_m_commit_blocks_attack1…` | The Plain attack is real. The Commit half only checks that keccak detects a changed ω after commitment | Yes: release ignores commitments entirely (P1-3, [RAN]) |
| `mutation_m_parity_and_rs_bounds_at_n100` | The decoder corrects 16 kernel errors and rejects 17; VerParity catches non-kernel garbage | Sound as a decoder test. It confirms P0-3 |
| `mutation_m_fo_reencryption_consistency` | The FO check rejects a malleated u0; honest subsets agree | Sound |
| `mutation_m_fork_k8…` | Attack 3 recovers S (real). The Fork2 half passes vacuously on `Err`, and only shows the K = 1 algorithm does not apply | Yes: Fork2 is broken by grinding (P1-4, [RAN]) |

Spot checks:
- **VerParity "zero leakage": true.** The vk_i are perfectly simulatable from B̂_full and ≤ t − 1 shares, because the P_B coefficients a′_l + Â·a_l are uniform. Note that vk reveals B̂_full at full precision. [INFERRED]
- The Gaussian sampler and V3S are covered in P2 and P1-6.
- DKG and Prep randomness are seeded from one test seed: acceptable for a harness, unacceptable as an API.

## 7. Parameters

- **σ0, recomputed** [RAN `est/c1est.py`]. The formula uses h_dkg = 34, Q = 2^{46}, B = Q·d·(2M+1)²/12.

  | Preset | V3S leakage | σ0 |
  |---|---|---|
  | K8 | none / with | 1.22 / 0.77 |
  | K9 | none / with | 3.24 / 2.05 |
  | K10 | none / with | 5.12 / 3.24 |

  - Their 1.73 for K8 is 1.22·√2 (dropping the factor 2) ✓.
  - So "k = 8 needs 2026/021's relaxed conventions" checks out.
  - "k = 10 under strict" also checks out, with h_dkg ≥ f + 1.
  - "k = 9 strict" holds only without V3S (P1-7).
- **Condition 2 (σ′_{p′} ≥ 1.17√q·η(Z^{2kd})).**
  - K10: needs 2^{31.9}, has 2^{33.3}.
  - K8: needs 2^{27.9}, has 2^{28.3} with V3S. [RAN]
- **Hardness cross-check** [RAN `est/fast.py`, core-SVP 0.292b, GSA primal uSVP; `lattice-estimator` needs sage, which is unavailable].

  | Instance | Core-SVP bits | Their MATZOV figure |
  |---|---|---|
  | K10 ek (σ0 = 3.24, n = m = 2560, q = 2^61) | 119.7 | 137.8 (matrix) / 146.1 (column) |
  | K8 ek (σ0 = 1.73) | 102.2 | — |
  | K8 ek (σ0 = 1.22) | 99.3 | — |
  | K10 ct (u0 only, σ_r = 0.85) | 109.5 | 136.3 |
  | K8 ct (u0 only, σ_r = 1.5) | 100.7 | — |

  - The k = 8 → k = 10 gap (≈ 17.5 bits on ek) matches theirs.
  - The absolute numbers are 18–27 bits under the claimed MATZOV figures. That is consistent with the cost-model difference, but it means "128-bit" holds only in the MATZOV gate-count model. In core-SVP terms the ciphertext side is ≈ 108–110 bits.
  - I could not reproduce the MATZOV figures: the scripts are absent.

## 8. Overclaims (checked against carbon-c1.md and IDEAS.md only after forming the above)

- **"the only known working construction … solving the September 2026 Ethereum Foundation open problem … zero extra BFT rounds, and 2f-collusion secrecy under standard MLWE + ModNTRU"** [READ carbon-c1.md:126].
  - Not a solution by the stated requirements: it needs a Pre message per proposal (L1 itself: "The strict target … is Prep plus Rel alone, with no Pre"), it is not publicly verifiable, and it is not robust against f.
  - "Working" fails P0-1 and P0-3.
  - "Zero extra rounds" fails P1-1.
  - "Standard ModNTRU" fails P1-5.
  - "2f-collusion" holds at most for *passive* coalitions. The report's own answer splits this way [READ carbon-c1.md:23]. Theorem 1 does not, and active |C| > f falls to Attack 3 and to the Fork2 grinding above.
- **"C1's open hint step (H4) proved … tightly … (no new assumption needed)"** [READ carbon-c1.md:9].
  - The hint mechanics are proved in a plausible form for one release per pool with w uniquely fixed.
  - "Tightly" is false.
  - "No new assumption" is not established (P1-5).
- **"Impossibility of one-message C1′"** [READ carbon-c1.md:43]: a technique barrier with a flawed probability step (§4).
- **"[RAN c1_params.py]"** [READ carbon-c1.md:12,54,55]: no such file exists.
- **"G-ROB … full BFT threshold"** [READ defs:140]: see P0-3.

## 9. What is solid

- **Algebra.** The KEM, decryption, exact first-block recovery under ν_b > 0, FO re-encryption, and releaser-oblivious exact Shamir combination all work. [RAN all 8 tests]
- **Attacks.** Attack 1 on C1-Plain and Attack 3 (forks → S) are real. [RAN]
- **vk_i leak nothing** beyond B̂_full. [INFERRED]
- **The Hyb_4 decoupling** (uniform w_fresh at Pre; hint masks and identity preimage sampled at Rel) is a genuine and correct adaptation of 2026/021 Hyb4 to dealt perturbations. It resolves L1's H4(a)/(b) *provided* the game guarantees one released (bh, id, w) per pool and w is fixed before honest ω are revealed.
- **Losing-outcome ω shares** on per-(h, v) pools are harmless.
- **σ0 and smoothing arithmetic** for K10 reproduces. [RAN]

## 10. What I did not check

- The MATZOV / lattice-estimator figures (no sage); NTRU-fatigue numbers; decryption-failure / κ = 128 correctness margins; wire sizes and benchmarks (`c1_bench` not run).
- The full proofs of ENP24 Thm 3/5/7, KLSS23 Thm 1, 2026/021 Lemma 15. I read statements and the hybrids used.
- The internals of the RS decoder (`shamir.rs decode_joint_rs`) beyond the tests.
- Constant-time behaviour; adaptive corruption; QROM; HotStuff-family consensus.
- Whether a matrix-NTRU TrapGen with 1.17√q quality exists in literature outside the cited sources.
- `docs/IDEAS.md` sections 1–6 for the ML-KEM lane (out of scope).

## 11. Reproduction

- **Copy:** `rsync -a --exclude target ~/dev/pqtr/ L20-c1-audit/ws/`.
- **Tests:** `CARGO_TARGET_DIR=L20-c1-audit/target cargo test --release -p pqtr-c1` (suite) and `… audit_` (my 3 tests, appended at the end of `ws/crates/pqtr-c1/src/tests.rs`).
- **Estimates:** `python3 est/c1est.py` (σ0 and smoothing; its core-SVP tail was superseded) and `python3 est/fast.py` (core-SVP).
- **Papers:** `pdftotext -layout` output in `L20-c1-audit/papers/`.
