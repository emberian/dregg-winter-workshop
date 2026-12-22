# L5: an ML-KEM IND-CCA proof in CryptHOL. What exists, what to do, what I wrote

20 December 2026. Tags: [READ] means I read the source named, [CLAIMED] means a third party says it and I did not check, [INFERRED] means my own reasoning.

## Decision: (c), a staged route

1. **For the paper now:** the construction's CryptHOL games keep the KEM abstract. They should assume IND-CCA *in the random oracle model*, meaning the adversary gets oracle access to G. The concrete game shape is `ind_cca` in the theory I wrote. The paper discharges the assumption by citing Almeida et al., CRYPTO 2024 (ePrint 2024/843, EasyCrypt), and it names the gaps between their model and final FIPS 203 (listed below).
2. **Separate track:** finish the generic FIPS-203-shaped FO⊥̸ theorem in CryptHOL that I started. It is reusable, and as far as I can find no Isabelle/CryptHOL version exists.
3. **Do not claim** "ML-KEM-768 (FIPS 203) is IND-CCA under MLWE in one proof assistant" for this paper.

Why not (a). Reusing the AFP IND-CPA proof and writing the FO transform gives IND-CCA for FO⊥̸ applied to the *AFP's idealized Kyber PKE*, not FIPS 203 ML-KEM. That PKE has a uniform matrix rather than one expanded from ρ, no NTT-domain keys, ideal noise rather than SHAKE expansion, an odd message encoding and no byte encodings (details below). The EasyCrypt proof is much closer to the standard. So (a) alone would weaken fidelity compared with citing EasyCrypt, and it costs months.

Why not plain (b). Citing EasyCrypt alone leaves two things unsaid:
- They proved the August 2023 draft (ipd), not final FIPS 203.
- Their theorem is single-user. Construction A has n validators × many slots, so many key pairs.

Both need a sentence in the paper. The multi-user step (a hybrid over key pairs, or a direct multi-user argument using the H(ek) salt in G's input) belongs in our own CryptHOL games.

**Effort estimate (a guess; I have not built any of it):**
- Fill the `sorry`s in the generic FO theory: 2–4 months for someone fluent in CryptHOL. The lazy-sampling step (`hop_dead`) has no library support in CryptHOL. EasyCrypt has its PROM library for this.
- Instantiate it with the AFP Kyber PKE, which needs the message-encoding and coin-distribution interfaces fixed: 1–2 months more.
- Bridge to the exact FIPS 203 K-PKE (seed-expanded Â, which means changing the AFP proof to a hashed-MLWE assumption; NTT-domain keys; ByteEncode/ByteDecode; SHAKE256 noise expansion as a PRF; G(d‖k) in key generation): another 2–4 months.
- End to end: roughly 5–10 person-months.

## What exists

### EasyCrypt: Almeida, Arranz Olmos, Barbosa, Barthe, Dupressoir, Grégoire, Laporte, Léchenet, Low, Oliveira, Pacheco, Quaresma, Schwabe, Strub, "Formally verifying Kyber, Episode V", ePrint 2024/843, CRYPTO 2024

[READ, ~/paperbin/formally-verifying-kyber-ep5-indcca-mlkem-easycrypt-2024-843.pdf; same file in the IACR mirror under 2024/843.]

- **Classical ROM only.** QROM is listed as future work (Section 1, "Limitations").
- **Which standard:** the ML-KEM *draft* (FIPS 203 ipd, August 2023), ML-KEM-768 only. Section 3.2 and Fig. 12 (`MLKEM_Op`) show the parts that bear on FIPS 203:
  - KeyGen expands with G(d). Final FIPS 203 uses G(d‖k) (FIPS 203 App. C.2).
  - They omit encapsulation-key validation on purpose (Section 3.2). FIPS 203 Section 7 requires input checks.
  - The ipd had swapped the matrix indices, and the final standard swapped them back (FIPS 203 App. C.2). This changes the concrete H in their Hashed-MLWE assumption by a transpose. [INFERRED]
  - Encaps is (K, r) = G(m‖H(pk)) and Decaps uses J(z, c) with re-encryption, which matches final FIPS 203 Algorithms 17–18.
- **FO variant:** FO_K = U⊥̸_m ∘ T with one oracle GH for (r, k) (Fig. 10). J is a PRF, not a random oracle (Section 5.2).
  - Theorem 2 (T, IND-CPA ⇒ OW-PCVA) and Theorem 3 (U⊥̸_m, specialised to T) are proved.
  - Theorem 4: Adv^IND-CCA_FOK ≤ Adv^PRF_J + Q·δ + 2(2q_GH+2)/|M| + 4·Adv^IND-CPA, with Q = 3(2q_GH+3)+1.
- **Assumptions in the main theorem** (Theorem 6, ML-KEM-768):
  - Hashed MLWE: A = SampleXOF(ρ), the standard's exact rejection sampler, not uniform.
  - SHAKE-256 is a PRF for noise (ε_prf) and for J (ε_J).
  - The key-generation smoothing G_coins is a PRG (ε_hs).
  - SHA3-512 is a random oracle only on the FO input length.
  - Bound: ϵJ + Q·(δ + ϵhs + 2ϵprf) + 2(2q_GH+2)/|M| + 8·ϵMLWE_H, with Q = 3(2q_GH+3)+5.
- **Correctness error δ:** defined as the probability of a noise experiment (`CorrectnessBound`). It is *not* numerically evaluated. They defer to Bos et al.'s heuristic computation (Section 1 "Limitations", Section 4).
- **Size of the development:** the paper gives no line count. I searched the text and found none. [READ, negative]
- **Where it lives now:** the formosa-mlkem README says it moved to formosa-libjade. A search snippet says the libjade spec "is a transcription of FIPS-203". [CLAIMED; I did not check whether libjade's proof was updated to final FIPS 203.]

### AFP "CRYSTALS-Kyber" (Katharina Kreuzer, September 2022; current release for Isabelle2026, 26 October 2026)

[READ: entry page and theory list; sources downloaded to .../L5-mlkem-crypthol/afp-src/CRYSTALS-Kyber]

- Covers the original (round-1-style, public-key-compressed) Kyber specification, the NTT and its convolution theorem, and a deterministic correctness lemma.
- Its abstract claims (1−δ)-correctness. The later entry's abstract (next section) says this probabilistic claim was flawed.
- A ring instance kyber3329 with n = 256, q = 3329, k = 3 (`Kyber_new_Values.thy` lines 146ff, in the Security entry).

### AFP "CRYSTALS-Kyber_Security" (Kreuzer, December 2023; current release for Isabelle2026)

[READ: Kyber_gpv_IND_CPA.thy, MLWE.thy, Correct_new.thy, Crypto_Scheme_new.thy, Delta_Correct.thy]

- `concrete_security_kyber` (Kyber_gpv_IND_CPA.thy l.173) states:
  `ind_cpa.advantage 𝒜 ≤ mlwe.advantage (kyber_reduction1 𝒜) + mlwe.advantage' (kyber_reduction2 𝒜)`
  for lossless 𝒜, in CryptHOL's `ind_cpa_pk` locale. The reductions are explicit, so the statement is not vacuous.
- **The scheme it covers** is the round-2/3 shape without public-key compression:
  - A is sampled uniformly from R_q^{k×k}, not expanded from ρ. Kreuzer's thesis (TUM 2025, Section 6.4) calls this a shortcoming.
  - Arithmetic is in the coefficient domain; key representation is not in the NTT domain.
  - s, e, r, e1, e2 are sampled ideally from one centred binomial distribution β_η. There is no PRF expansion and no η1/η2 split.
  - The ciphertext is compress_vec du / compress_poly dv.
  - The IND-CPA message encoding is `plain_to_msg`, which reads a bit list as one integer and maps it to a *constant* polynomial (Kyber_spec.thy l.323, `to_module`). That is not FIPS 203's bit-per-coefficient encoding.
  - There are no byte encodings.
- **δ-correctness** (`delta_correct_kyber`, Correct_new.thy l.342) is proved for δ_kyber, which is the HHK-style quantity E[max_m Pr[failure event]]. The originally published δ could not be formalized; the entry's abstract and Kreuzer's thesis report a counterexample. There is no numeric value.
- **Mismatch inside the entry:** δ-correctness is over messages `Msgs` (polynomials with 0/1 coefficients), while IND-CPA is over bit lists via `plain_to_msg`. They are two different message interfaces, so an FO theorem cannot take them as one PKE without a fix.
- **No KEM, no FO, nothing for IND-CCA.**
  - [READ] Kreuzer's thesis, Section 6.4: "The next steps include formalizing the FO transform to get the Kyber KEM from the PKE".

### A generic FO/KEM transform in Isabelle?

- **AFP: none found.** [READ] The AFP topic page Computer science/Security/Cryptography lists: Polynomial_Commitment_Schemes, Compressed_Oracles, Oneway2Hiding, Hidden_Number_Problem, Babai_Nearest_Plane, Coppersmith_Method, CRYSTALS-Kyber_Security, Crypto_Standards, CVP_Hardness, Constructive_Cryptography(_CM), Sigma_Commit_Crypto, Game_Based_Crypto, CryptHOL, Elliptic_Curves_Group_Law, RSAPSS. None has a KEM or FO transform.
  - Game_Based_Crypto has IND-CPA/IND-CCA2 for PKE, a PRF locale and a random oracle, but no KEM notion.
- **Oneway2Hiding** (Heidler and Unruh, June 2025) formalizes the semi-classical O2H theorem. **Compressed_Oracles** (Unruh, December 2025) formalizes compressed oracles. Both are quantum foundations and do not contain FO. [READ entry abstracts]
- **qrhl-tool:** Unruh verified HKSU's FO (QROM) there (ePrint 2020/962: 3455 lines of qRHL plus 1727 lines of Isabelle). qrhl-tool is built on Isabelle but is not CryptHOL/AFP, and HKSU's variant is not FIPS 203's. [READ abstract and intro snippet via search]

### The FIPS 203 transform, for reference

[READ, ~/paperbin/2024-nist-fips-203-ml-kem-standard.txt: Algorithms 13, 16–18, App. C]

- KeyGen_internal(d, z): K-PKE.KeyGen(d) expands (ρ, σ) ← G(d‖k), and dk = (dk_PKE‖ek‖H(ek)‖z).
- Encaps_internal: (K, r) ← G(m‖H(ek)) and c ← K-PKE.Encrypt(ek, m, r).
- Decaps_internal: m′ ← Decrypt, (K′, r′) ← G(m′‖h), K̄ ← J(z‖c), c′ ← Encrypt(ek, m′, r′), and K′ ← K̄ if c ≠ c′.

**Correction to belief 3.** FIPS 203 *does* hash the public key into the key derivation, through G(m‖H(ek)). Compared with round 3, it dropped two things (App. C.1):
- the step m ← H(m), and
- the hash of the ciphertext in the shared-secret derivation.

It also added input checks.

## What I wrote, and whether it builds

Files (not committed):
- `~/dev/dregg-winter-workshop/docs/papers/consensus-release/isabelle-mlkem/ROOT`: session `MLKEM_FO = CryptHOL + sessions Game_Based_Crypto`.
- `~/dev/dregg-winter-workshop/docs/papers/consensus-release/isabelle-mlkem/FO_Implicit_Rejection.thy`

**It has not been built.** `ISABELLE_READY` did not exist when I checked, three times between reading steps. No Isabelle ran on any machine. Expect small syntax and type errors on the first build.

Contents:
- **Locale `fo_kem`.** The inner scheme is abstract:
  - `key_gen`;
  - `enc :: 'pk ⇒ 'msg ⇒ 'coin ⇒ 'cipher`, deterministic given the coins;
  - `dec :: 'sk ⇒ 'cipher ⇒ 'msg`, total as in FIPS;
  - `H :: 'pk ⇒ 'h`;
  - the PRF `J :: 'z ⇒ 'cipher ⇒ 'key`.
- **Definitions:**
  - `lazy_ro`, a lazily sampled random function;
  - HHK δ-correctness (`delta_correct`, the same quantity as AFP's `expect_correct`);
  - an IND-CPA game with explicit coins;
  - the PRF game for J (the AFP `prf` locale);
  - the KEM `kem_key_gen` / `encaps` / `decaps`, line by line after FIPS 203 Algorithms 16–18, with G a random oracle on (m, H(ek));
  - the ROM IND-CCA game `ind_cca`, with a G oracle plus a decapsulation oracle that refuses c*;
  - query-bound and losslessness predicates.
- **Explicit reductions** (not existentially quantified, so the bound is not vacuous):
  - `prf_reduction`, built with CryptHOL `inline`;
  - `cpa_reduction`, which simulates without dk: G(m, H ek) = (R(enc ek m r), r) and Decaps(c) = R(c). It outputs whether the adversary queried m0.
- **Main theorem `ind_cca_bound`** (`sorry`):
  `Adv^IND-CCA ≤ Adv^PRF_J(prf_reduction 𝒜) + (2qG + qD + 2)·δ + 2·Adv^IND-CPA(cpa_reduction 𝒜) + qG/|M|`.
  - This is my own direct game sequence, derived on paper and not checked. Compare HHK's (2q_RO+q_D)δ + 3q_RO/|M| + 3·Adv^IND-CPA, with J a random oracle [READ, 2017/604 Section 3.3 table], and EasyCrypt's Theorem 4 above.
- **`kem_correct`:** `delta_correct δ ⟹ kem_fail ≤ δ` (`sorry`).
- **Game skeleton:** hybrid oracles `hyb_G`, `hyb_D_real`, `hyb_D_dead`, `hyb_D_nodead` and games `game1`, `game3`, `game3'`, `game4`, each with a hop lemma stated (all `sorry`):
  - `hop_prf`
  - `hop_link` (identical until bad)
  - `bad_bound_game1`, which is (qG+qD+1)δ via CryptHOL's `interaction_bounded_by_exec_gpv_bad`
  - `hop_dead` (drop an unused oracle query; this needs a lazy-sampling lemma CryptHOL lacks)
  - `hop_unlink` (identical until bad or a query at m*)
  - `game4_half`
  - `game4_flag`

  The hops add up to the main bound. [INFERRED]

**Proved:** only `lossless_lazy_ro`, a one-line simp proof, and even that is unchecked.
**`sorry`:** `kem_correct`, `ind_cca_bound`, and the seven hop lemmas. Nothing of substance is proved.

**Notes for the lane writing the construction's games:**
- To match EasyCrypt's theorem, the abstract KEM needs the ROM shape: the adversary and the scheme share oracle G. Construction A's other hashes (seed PRF, Merkle commitments, AEAD) must be domain-separated from SHA3-512 on m‖H(ek).
- After seed release, slot s's key pair is public. IND-CCA is only used before release, and the slot seeds come from PRF(master_j, s), which is one PRF hop at the construction level.

## The cold reviewer's question

> "Does your FO statement match FIPS 203's exact transform (implicit rejection, the hash and KDF inputs it actually uses), and does the AFP IND-CPA proof match FIPS 203's K-PKE, or round-3 Kyber?"

**FO statement: it matches the structure and inputs of FIPS 203 Algorithms 16–18, with these stated modelling differences.**
- (K, r) = G(m‖H(ek)) on encapsulation. Decapsulation uses the stored h, recomputes c′ = Encrypt(ek, m′, r′), and returns K′ when c = c′, else K̄ = J(z‖c).
- There is no separate KDF, no hash of c, and no hashing of m first, as in final FIPS 203.
- G is a random oracle on pairs (m, h) rather than on 64-byte strings, which is equivalent through a bijection.
- J is a PRF keyed by z (as in EasyCrypt), not a random oracle (as in HHK).
- H is a fixed function.
- Input checks (FIPS 203 Section 7) are not modelled.
- Byte encodings are abstracted into equality on `'cipher`. If `'cipher` is instantiated with byte arrays this is FIPS's comparison.
- K-PKE.KeyGen's G(d‖k) expansion sits inside the abstract `key_gen`.
- The coins r are uniform; their SHAKE256 expansion sits inside `enc`, so its loss belongs to the inner scheme's assumptions.
- The game is single-key.
- None of the bound is proved yet.

**AFP IND-CPA: it matches neither FIPS 203's K-PKE nor round-3 Kyber exactly.** It is closest to the round-2/3 Kyber *paper* scheme (no public-key compression), idealized:
- uniform A, not SampleNTT(ρ‖j‖i);
- no NTT-domain keys;
- ideal β_η noise with one η, not SHAKE256-expanded CBD with η1/η2;
- a non-standard message encoding (a constant polynomial);
- no byte encodings.

Its δ-correctness theorem uses a different message interface from its IND-CPA theorem.

## What I did not read

- **HHK 2017/604:** I read only the statements of Theorems 3.2 and 3.6, the bound table in Section 3.3 and the δ definition. I did not read the proofs.
- **EasyCrypt artifact:** not read. I relied on the paper's statements, figures 5–7, 10 and 12, and Sections 3.2, 4.1, 5 and 6.
- **formosa-libjade:** I did not check its current proof or which FIPS 203 version it targets.
- **Kreuzer's thesis:** I read only Sections 4.3, 6.3–6.4 and the conclusion paragraphs.
- **AFP CRYSTALS-Kyber:** I skimmed the deterministic correctness and NTT theories, not their proofs.
- **AFP IND-CPA proof body:** I did not read lines 180–986 of Kyber_gpv_IND_CPA.thy, only the statement, the reductions and the final chain.
- **Unruh's qrhl FO (2020/962):** only the abstract and intro snippet.
- **Barbosa–Hülsing (2023/755) and Maram–Xagawa (Kyber FO, QROM):** not read.
- **Bos et al. 2018 (Kyber):** not read.
- **CryptHOL lemmas:** I read the statements of `exec_gpv_oracle_bisim_bad_full`, `identical_until_bad`, `interaction_bounded_by_exec_gpv_bad`, `exec_gpv_inline`, `exec_gpv_bind_materialize` and the `inline` signature, but no proofs. I did not confirm that no lazy-sampling lemma exists elsewhere in the AFP; I only grepped CryptHOL and Game_Based_Crypto.

**Sources:** papers came from ~/paperbin and the local IACR mirror (2017/604, 2024/843). I fetched from the web the AFP entry pages and tarballs (CRYSTALS-Kyber, CRYSTALS-Kyber_Security, Game_Based_Crypto, CryptHOL, Oneway2Hiding, Compressed_Oracles, Crypto_Standards), Kreuzer's thesis PDF, and the formosa-mlkem README. I ran 4 Kagi searches.
