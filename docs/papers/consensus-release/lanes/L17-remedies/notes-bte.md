# Negative result (2): post-quantum non-inclusion privacy — the BTE and batched-IBE literature compared with our EPE model

Yardstick: release per (authority, event), independent of any ciphertext. Static corruption below t, rogue keys, and honest seeds possibly leaked below t. Post-quantum. Construction A ciphertext: 112,198 B at n=100.

## 0. Headline

- No paper here gives non-inclusion privacy that is post-quantum, has concrete numbers, and keeps validators away from ciphertexts.
- The only post-quantum concrete numbers are Tree-BTE's (2026/2463), and they are partly estimates:
  - Client ciphertext: 887.5 KB with honestly sampled noise, or 2.32 MB with the worst-case bound that CCA needs [READ 2026/2463 Table 3].
  - Each server sends one 9.7 KB partial decryption per batch [READ §3.2, after Table 4].
  - Partial decryption takes 21.7 ms per server [READ Table 4].
- **Correction to the brief.** The "~20 s per server" figure is not the cost of each server's release:
  - The 20.4 s in Table 5 is "threshold decryption and tree-traversal decryption" for the whole batch [READ Table 5 caption].
  - The tree traversal (Steps 1..D) needs only K(0) and the ciphertexts. Once K(0) is public, anyone can run it [READ §2.2 Steps 1–d; INFERRED that it is public work].
  - So the secret-key work per server is about 21.7 ms and 9.7 KB. The 20 s is one public decryption job (parallel by level, §3.2).
- **What every BTE breaks in our model.** The partial decryption is a function of the included ciphertexts:
  - In Tree-BTE it is a function of their aggregated TMHE parts.
  - In BTX and 2026/2205 it is a function of their ct_1 group elements.
  - It also uses one long-lived threshold key. One partial decryption on a wrongly formed aggregate opens a non-included ciphertext. A single collusion of t servers opens every ciphertext ever sent.
- **Batched IBE comes closest to our shape** (BLT25 = 2025/1254, XZC26 = 2025/2158, 2026/2822, 2026/2919). There the release depends only on the set of identity tags or a digest of them, never on ciphertexts.
  - 2026/2919 matches our shape exactly: each authority's share is a function of (digest, epoch), one round, adaptive, plain-model LWE.
  - But its only concrete numbers are a 303.89 MB ciphertext per bit, and 4.62 GB with an 874.80 MB batch key in a 3-of-5 threshold prototype with a trusted dealer [READ 2026/2919 §9 Tables 2–3].
  - BLT25 at λ=128 would need "hundreds of terabytes" for one sampler matrix [READ 2026/2919 §9].
  - Every lattice batched IBE uses a trusted dealer or authority plus a long-lived master key.
- **A cheap remedy that avoids BTE** [INFERRED, §7]:
  - "Ticketed lanes": per-(operator, slot, ticket) ML-KEM keys derived from a GGM tree, with tickets assigned at admission and included in order.
  - It keeps our ciphertext size (112 KB) and stays ciphertext-independent.
  - With in-order inclusion it releases about 1–12 GGM nodes per operator per block (≤ 0.8 KB). With random inclusion of 1,024 out of 4,096 it releases about 892 nodes (≈ 28.5 KB).
  - The price is an admission or reservation step, and a bounded ticket space instead of a random 2^128 index.

## 1–5. Per paper

### 2026/2463 Tree-BTE (Agarwal, Das, Gilkalaye, Pinkas, Rindal)
1. **Post-quantum or not.** Generic over KMHE + TMHE [READ §2.1].
   - The PQ instance uses Willow's RLWE KAHE (KMHE) and Willow's RLWE threshold AHE (TMHE) [READ §3.2]. Both are RLWE, standard model; the CPA scheme needs no random oracle.
   - CCA needs a simulation-secure NIZK [READ Corollary 2.2]. For RLWE that means a lattice NIZK of short keys and errors. It is not costed anywhere [INFERRED].
2. **Costs (B=1024, index space 2^128, L=4, D=64).**
   - Ciphertext: 887.5 KB probabilistic / 2.32 MB deterministic [READ Table 3]. The deterministic bound is the one that holds "including one that contains ciphertexts whose norms are only guaranteed by a proof, as in the CCA-secure variant" [READ §3.2 Parameters]. So a CCA-robust PQ deployment costs 2.32 MB per ciphertext, plus a lattice NIZK, plus 43.0 s for the public decryption [READ §3.2, after Table 5].
   - Partial decryption: 9.7 KB, independent of B, at 21.7 ms [READ Table 4, §3.2].
   - Combining t=100 shares: 450 µs [READ Table 4].
   - Measurement caveat: the deterministic-column TMHE timings were measured with log q2 = 96 and 2 shares, not 80 and 100 [READ Table 4 ‡].
   - Status: "partially implement[ed]" [READ abstract]. The RLWE figures are estimates built from per-operation timings [READ Table 5 "Estimated"].
   - Aggregating a batch: about 0.16 s [READ §3.2].
   - Public tree decryption: 20.4 s single-core [READ Table 5].
   - Setup: Willow's AHE key. In Willow this is a verifiable additive DKG with Shamir resharing and ZKPoKs against rogue keys [READ 2024/936 §4 "RLWE-based verifiable AHE", §5.2 "Robust DKG"]. The ring elements a_b and pk are derived from a seed [READ §3.2 Ciphertext size]. No CRS beyond that.
3. **Security.**
   - IND-CPA against fewer than t corruptions [READ §2.1, Theorem 2.1 (informal)]. IND-CCA via NIZK [READ Corollary 2.2].
   - Tree-BTE states nothing about static vs adaptive or robustness.
   - Willow proves security against a static ("non-adaptive") active adversary corrupting a minority [READ 2024/936 §1 line "non-adaptive active adversary", Theorem 2]. Its flooding noise is exponential in the statistical security parameter [READ 2024/936 §2].
4. **Fit with our model.**
   - **What a server sees.** It decrypts ct* = Σ TMHE.Enc(pk, k_i^(0)) over the batch [READ §2.2 Step 0]. ct* is a function of the included ciphertexts.
     - To know ct* is the right aggregate, a server must either sum the TMHE parts of the included ciphertexts itself (1,024 × 48.6 KB ≈ 50 MB) or trust an aggregator [INFERRED].
     - The "aggregated batch" (one KMHE ciphertext per occupied node) is about 60,216 × 4 × 1024 × 26 bits ≈ 0.80 GB for RLWE [INFERRED from Table 5 occupied nodes and Table 2 parameters]. The client ciphertexts of a block total 0.91 GB (2.38 GB deterministic).
   - **Per-ciphertext work.** Partial decryption is O(1) per server. The aggregation is O(B) additions.
   - **Key lifetime.** The key is long-lived and comes from a DKG. Any partial decryption a server releases on an aggregate that contains a non-included ciphertext's TMHE part opens that ciphertext: by the security argument, a ciphertext stays private only if "no partial decryption of a sum containing it is ever released" [READ §2.3 Security proof (informal)].
   - **If t collude once.** They can decrypt any TMHE part, so every past and future ciphertext opens [INFERRED].
   - **Epochs and collisions.** No epochs. A random index from 2^128 makes accidental collision negligible. "Index-copy" attacks, where an attacker reuses an honest ciphertext's index, are deferred to [AFP25, CGPP24] [READ §4 Discussion].
5. **Layering.** It layers with construction A only as the 2-of-2 split of 2025/2048 (see below). The BTE half brings its long-lived key and its ciphertext-dependent release with it.

### 2026/2087 Batched and weighted threshold encryption with silent setup (Agarwal, Chairattana-Apirom, Das, Gilkalaye)
1. **Not post-quantum.**
   - Pairing groups, security proven in GGM (+ROM) [READ abstract, Table 1 last row, Theorem 5.6].
   - IND-CCA via SE-NIZK [READ Theorem 5.7].
   - It points to lattice work (BLT25, XZC26, and HSW 2025/1384 for silent threshold) [READ §1 "Additional Related Work"].
2. **Costs.**
   - Only asymptotic and in group elements: ciphertext 2 G1 + 2 Zp, per-party download N G1, decryption BW + B log B [READ Table 1].
   - No implementation.
   - Setup: a trusted one-time Setup samples t and c and publishes punctured powers of c [READ §5 "Policy enforcement in the public parameters"]. Party keys are then silent (registered by each party itself) [READ §1].
3. **Security.**
   - Adaptive registration of malicious keys, no adaptive corruption, and a "low-threshold" style oracle [READ §4.3, Remark 4.3].
   - Robustness covers rogue-key attacks [READ §4.3 Robustness].
4. **Fit.**
   - Batch- and index-independent [READ §1].
   - The partial decryption is computed over the batch's ciphertexts, as in BTX [INFERRED from its stated BTX lineage, §1; I did not read Fig. 5 in detail].
5. Gives nothing post-quantum to layer.

### 2026/2205 "DKG Is All You Need" (Policharla)
1. **Not post-quantum.**
   - The pairing scheme rests on DBSDH [READ abstract, Table 1, Theorem 3].
   - The pairing-free ramp scheme rests on DDH [READ App. A, Theorem 4].
2. **Costs.**
   - Asymptotic only.
   - Ciphertext: 2 G1 + 1 G2 + message + 2 F of NIZK [READ abstract].
   - Partial decryption: one G1 element, pd_j = sk_j · Σ[k_i]_1 [READ §1 Overview].
   - Setup: just a DKG of a random value; public parameters are O(n) and independent of B [READ abstract, Table 1].
3. **Security.**
   - B-IND-CCA with static corruption: "A first outputs a subset S" [READ Definition 3].
   - Robustness and rogue-ciphertext security [READ Theorem 2].
4. **Fit.**
   - The partial decryption sums the batch's [k_i]_1, so the server needs ct_1 of every included ciphertext and does O(B) group additions [READ §1].
   - Long-lived DKG key. No epochs, and censorship-resistant [READ Table 1 "This work"].
   - **Two useful observations:**
     - "Bootstrapping" [READ §1]: any linearly homomorphic threshold encryption becomes BTE by encrypting the randomness k and decrypting Σk_i once. This is the same pattern as Tree-BTE's root key. A post-quantum instance would need lattice ciphertexts that are linearly homomorphic and whose "randomness reveal" decrypts all B. Tree-BTE is in effect that instance [INFERRED].
     - The ramp packed-sharing variant (t ≥ f + 2ℓ − 1) has partial decryptions of 2B/(t−f) elements under DDH [READ App. A].
5. A post-quantum ramp analogue (packed threshold Regev) is not given here [INFERRED].

### 2026/2822 Threshold batched ABE from succinct LWE (Murshid, Sarkar, Mandal)
1. **Post-quantum, as a "candidate".** Assumes ℓ-succinct LWE plus a share-uniformity property of the ramp sharing [READ abstract, Theorem 3, §3.6]. Standard model.
2. **Costs.**
   - Asymptotic only. q ≥ 2^k [READ §5].
   - The ciphertext is (x, tg, c_in, c_1..c_k, c_bat, c_tg, c_out): (k+3)·m + h elements of Z_q, with m ≥ 2ℓ log q [READ §5 Enc, §3.6]. No numbers anywhere.
   - **Setup: a trusted authority** holds the trapdoor T_A and the sharing of D. It issues fresh preimages R_{i,j} to every party for every (digest, policy, tag): "this is not a dealer-free key-issuance mechanism" [READ §2.2 "Threshold key generation", §5 KeyGen].
3. **Security.**
   - Query-selective security with a ramp gap (t_priv < t_rec) [READ §4.3, Theorem 3].
   - No robustness proof.
4. **Fit.**
   - PDec(sk_i, S, ct) is **per ciphertext**: d_i = c·R_{i,j} + smudging for each ciphertext [READ §5 PDec]. Communication is therefore linear in B per server. It is not a BTE in the mempool sense.
   - Ciphertexts carry a batch label tg (epoch-bound) [READ §5 Enc/PDec].
   - The dealer can decrypt everything [INFERRED from msk = T_A and D].
5. **Verdict on layering.** No. The key shape (a per-batch key from a dealer) is the opposite of ours.

### 2025/2048 Time-lock encrypted storage tTLES (Agarwal, Babel, Das, Gilkalaye)
1. **Generic** (tIBE + IND-CCA BTE with associated data, black box) [READ §1.2, Fig. 5, Theorem 1].
   - It is instantiated only with threshold Boneh–Franklin IBE, which is pairing-based [READ §2.1 "Concretely…[2]"].
   - Post-quantum only if both halves are.
2. **No numbers.**
3. **Security.**
   - tTLES security game: a static adversary corrupting t < n [READ §2 Threat model, Fig. 4, Definition 12].
   - Robustness needs t < n/2 [READ Definition 13].
4. **Fit. This paper is precisely "our model + BTE".**
   - The message key is s1 ⊕ s2 [READ Fig. 5].
   - s2 sits under tIBE with identity τ. Its key k_τ is issued once per time, independent of ciphertexts. This is our per-(authority, event) release, and construction A can play this role [INFERRED].
   - s1 sits under BTE with ad = τ. It is batch-decrypted at inclusion time [READ §4.1].
   - Non-inclusion privacy comes **entirely** from the BTE half [READ §1.2, Lemma 1 split into events E/F].
   - Associated data τ prevents an attacker from re-submitting a ciphertext under a different time [READ §2.2].
5. **Layering.** This is the answer to "can BTE be layered with A".
   - Yes: ciphertext = A(slot)-seal of s2 ‖ BTE(s1, ad=slot) ‖ DEM.
   - Cost [INFERRED]:
     - n=100: 112 KB + 0.89 MB (Tree-BTE CPA) ≈ 1.0 MB per ciphertext.
     - n=2000: 2.24 MB + 0.89 MB.
     - Release: a slot seed plus one 9.7 KB partial decryption per server per block.
   - The BTE half is still ciphertext-dependent with a long-lived key. The A half adds nothing to non-inclusion privacy: once the slot seeds are out, non-included ciphertexts rely on BTE alone.

### 2026/754 BTX (Agarwal, Das, Gilkalaye, Rindal, Shoup)
1. **Not post-quantum.**
   - BLS12-381, with a q-type assumption + SE-NIZK [READ 2026/2087 Table 1 row "BTX"; READ 2026/754 §4.1].
   - CCA via a Schnorr-style NIZK on r [READ §3 Step 4].
2. **Costs.**
   - Ciphertext: |G1| + |GT| + NIZK [READ Table 1].
   - Partial decryption: one G1 element. σ_j = Σ_ℓ ⟨τ^ℓ⟩_j · ct_{ℓ,1}, an MSM of size B at 0.019 ms per item at B=512 [READ §3 Step 3, Table 4].
   - Whole decryption at B=512: ≈ 598 ms single-core [READ abstract].
   - **Setup: KeyGen samples τ and Shamir-shares every power τ^i** [READ Fig. 3 KeyGen]. This is a trusted dealer, or an MPC of powers (2026/2205 Table 1 lists it as "MPC").
   - The secret key grows linearly in B_max [READ §1].
3. **Security.** CCA with **static** corruption only: "we are crucially assuming static corruptions" [READ Theorem 7.3 and following note]. Robust for t < N/2 [READ Definition 4.9].
4. **Fit.**
   - The server **must see ct_{ℓ,1} of every included ciphertext and does O(B) per-ciphertext work** [READ §3 Step 3].
   - Epochless and collision-free, with no index [READ abstract, Table 1].
   - Long-lived τ. If t collude, τ opens everything.
5. Pairing baseline only.

### Followed references (local mirror)
- **2025/1254 BLT25, threshold batch IBE without epochs** [converted to txt/2025-1254.txt].
  - **Assumptions.** Lattice batch IBE from **LWE + random oracle** [READ §1 "Our contributions", Theorem 5]. Selective identity; static corruption of up to τ−1 parties [READ Definition 6 game "Setup: A sends … S … of size at most τ−1"].
  - **Release shape.** Pre-decryption depends only on the **list of identity tags**, never on ciphertexts: PreDec(sk, (r_i)) [READ §1].
  - **Threshold protocol.** Two rounds of threshold Gaussian preimage sampling [READ §6.1–6.2].
  - **Setup.** TGS.Setup is a dealer that Shamir-shares the trapdoor T_C and deals pairwise PRF seeds [READ §6.1].
  - **Sizes, asymptotic only.** |ct| = (1+m+t+m) log q and |pk| = n(2t+m) log q [READ §6.3]. Flooding of 2^Ω(λ) multiplies all sizes by λ [READ Remark 3]. No concrete parameters.
  - **Replicated identities.** Releasing a key for a set containing tag r opens every ciphertext with tag r. The proposed fix is tag = the sender's signature pk, with the chain enforcing a signature [READ §1.2].
  - **Lattice BEAT-MEV.** App. A.4 sketches BLMR-PRF + threshold Regev, with |ct| = O_λ(k^3) and |sbk| = O_λ(k^2), asymptotic only [READ A.4].
- **2025/2158 XZC26, batched IBE from lattices in the standard model** [converted to txt/2025-2158.txt].
  - ℓ-succinct LWE, selective [READ abstract, §2 Security].
  - |mpk| = O(log^6 B), |sk| = O(log^2 B), |ct| = O(log^2 B) [READ Table 1].
  - Ciphertexts carry a batch label, so it is epoch-bound [READ §1.3 "Note that the above…label"].
  - Encryption time scales with B [READ §1.3].
  - The threshold version is only a sketch ("BKP13 … two rounds") [READ §1.3 "Threshold Extension"]. No concrete numbers.
- **2024/936 Willow** [converted, read §2, §4, §5.2 only for the TMHE trust model]. Facts are cited under Tree-BTE above.
- **2026/2919 Cheng–Datta, "Adaptively Secure Batched IBE from LWE"** [converted to txt/2026-2919.txt; read §1, §2 opening, §8, §9 in full; skimmed §5–7].
  1. **Post-quantum.**
     - Plain model: LWE with a superpolynomial modulus-to-noise ratio, because noise flooding is needed for the laconic-encryption component [READ §1 "Our Results", "Efficiency comparison"].
     - A ROM variant uses tagged receiver non-committing encryption and achieves a polynomial ratio [READ §1].
     - Adaptive choice of challenge identity and epoch.
     - **At most one batch key at the challenge epoch** [READ §1, after "Our Results"; Table 1 note].
  2. **Costs.**
     - Asymptotic: |pp| = O_λ(1), |batch key| = O_λ(1), |ct| = O_λ(k) for k-bit identities, independent of the batch size, with no batch bound at setup [READ Table 1].
     - **Concrete, non-threshold prototype** (32-bit identities, 1-bit messages, batch of 16, about 128-bit security, Apple M5) [READ §9 Table 2, Table 3]:
       - Ciphertext: **303.89 MB per bit**.
       - Batch key: ≈ 79.11 MB.
       - Digest: 2.59 KB.
       - IPFE key generation: 134.38 s.
       - Encryption: 13.13 s.
       - Tree build for 16 identities: 18.23 s.
       - Decryption: 2.65 s per ciphertext.
     - **Threshold prototype** (3-of-5, EMP garbling + threshold IBE of [BdLP26], **trusted dealer**) [READ §9 "Threshold construction"]:
       - Ciphertext: **4.62 GB**.
       - Batch key: 874.80 MB.
       - Encryption: 312.38 s.
       - Key generation: 97.56 s.
       - Decryption: 7.01 s.
  3. **Threshold.**
     - Generic, via threshold FHE: the master key and a PRF seed are TFHE-encrypted at a trusted setup.
     - Each authority homomorphically evaluates C_{d,t} = BIBE.KeyGen(msk, d, t; F_s(d,t)) and outputs a TFHE partial decryption [READ §8 construction].
     - One round, adaptive against **static** corruptions [READ Theorem 8.1].
  4. **Fit.**
     - **This is the only paper in the set whose release is exactly our shape.** Each authority's share is a function of (digest d, epoch t) only.
     - The digest is one SIS-Merkle root over the included identities, computable by anyone [READ §1 "In our LE–IPFE construction…"].
     - Authorities never see ciphertexts.
     - Epoch-bound: at most one batch key per epoch, so equivocation (two batch keys at one height) is outside the security notion.
     - Long-lived master key under TFHE. A one-time collusion of θ opens everything [INFERRED from §8].
     - Identity-copy risk as in BLT25 [INFERRED].
  5. **Verdict.** It proves the shape is achievable post-quantum. The concrete cost (GB ciphertexts, minutes of encryption, trusted dealer) is about 4–5 orders of magnitude from usable.
     - Its §9 also gives the **only concrete statement about BLT25**: at λ=128, 32-bit identities and a batch of 16, "one dense matrix in its sampler would require hundreds of terabytes of memory" [READ §9 "Comparison with BLT25"].
- **2026/1452 Policharla, "Labeled Multi-Key Batched IBE"** [skimmed §1].
  - Pairing-based, GGM [READ abstract, §2].
  - Allows q keys per label: CRS ≈ 750 MB at q=2000 on BLS12-381 [READ §1].
  - Conceptual result: batched IBE ⇔ multi-message signature + extractable witness encryption for its verification relation [READ abstract].
  - [INFERRED] A post-quantum analogue would need efficient extractable witness encryption for a post-quantum signature's verification. None is known, which is consistent with the lattice schemes falling back to trapdoor sampling, laconic function evaluation and FHE.
- **2025/1254 is not pairing-only.** Its main construction is LWE+ROM (§5–6). Only §9 is trilinear-map-based [READ §1 "Our contributions"].
- **2026/2697 batched threshold predicate encryption from succinct LWE** [abstract-only]. It needs ℓ-succinct LWE + signatures + **compute-and-compare obfuscation**, and it is query-selective one-sided [abstract]. No usable cost. Already listed in WANTED.md.

## 6. Verdict

- **Is there now a post-quantum scheme with concrete numbers that gives non-inclusion privacy in our threat model?** No.
  - **Best concrete number.** Tree-BTE RLWE, all at B=1,024, independent of n:
    - Probabilistic bound (CPA): 887.5 KB per ciphertext, 9.7 KB and 21.7 ms per server per batch, plus 20.4 s of public single-core decryption.
    - Deterministic bound, as CCA needs: 2.32 MB, plus a lattice NIZK, plus 43.0 s.
    - Sources: [READ 2026/2463 Tables 3–5].
  - **What is missing for our model:**
    - (a) **The release is ciphertext-dependent.** Servers decrypt an aggregate of the included ciphertexts' TMHE parts, so they must see them (≈50 MB per block) or trust an aggregator. One release on a bad aggregate is a decryption oracle on the long-lived key.
    - (b) **Long-lived DKG key** (Willow's verifiable additive DKG). One-time collusion of t servers opens every past non-included ciphertext. Erasing per-slot keys gives no forward security, because there are no per-slot keys.
    - (c) **CCA and robustness for the RLWE instance are not costed** (no NIZK), and the timings are estimates.
    - (d) **Static corruption only**, throughout the literature.
    - (e) **Our rogue-key threat** is answered only by Willow's ZKPoK-verified keygen. That is not free.
  - **Lattice batched IBE** has the right release shape (a function of tags or a digest):
    - BLT25, XZC26 and 2822 are asymptotic, dealer-based, and selective.
    - 2026/2919 is adaptive and ciphertext-independent, with a one-round share computed from (digest, epoch). But it costs 303.89 MB per ciphertext bit (non-threshold) or 4.62 GB (3-of-5 threshold, trusted dealer) [READ 2026/2919 §9].
    - All of them carry a long-lived master key and at most one key per epoch.
  - **The shape is achievable post-quantum; the cost is not**, by about 4–5 orders of magnitude.

## 7. Alternatives that avoid BTE [INFERRED throughout; arithmetic RAN with python3 -I]

Parameters: n=100, t=67, M=4,096 tickets per slot, k=B=1,024 included.

### (a) Ticketed lanes
- **Mechanism.**
  - Each operator i derives per-ticket ML-KEM keygen seeds as leaves of a depth-12 GGM tree under its slot seed. It commits a Merkle root over H(ek_{i,s,j}).
  - A sender first obtains an exclusive ticket j for slot s. For example, a reservation transaction in block s−1 binds j to the sender's signing pk, and only ciphertexts signed by that pk count for ticket j.
  - The sender seals exactly as in construction A, but to ek_{i,s,j} for each i.
  - **Event** = "ticket j of slot s was included in the finalized block". Operators read only the block's ticket list (≈2 KB), never a ciphertext, and release seeds for exactly the included tickets.
- **Ciphertext.** Unchanged: 112,198 B + 2 B ticket id.
- **Release per operator per block.**
  - (i) Independent 64 B seeds: 64 KiB per operator, 6.55 MB over n=100.
  - (ii) GGM cover of a random 1,024-of-4,096 set: about 892 nodes (≈28.5 KB at 32 B), plus a Merkle multiproof of about 1,542 hashes (≈49 KB). That is 7.8 MB in total over n=100 [RAN].
  - (iii) If tickets are issued in order and the block includes a contiguous prefix: cover = popcount-style ≤ log2 M nodes (exactly 1 node for [0,1024) of 4,096), with a 2-hash proof. Per-operator release is then under 0.1 KB; with 1, 8 or 32 censored holes it is about 11, 50 or 137 nodes [RAN].
- **Compared with Tree-BTE per block of 1,024.**
  - Ciphertexts: 115 MB vs 909 MB (or 2.38 GB).
  - Releases: 0.01–7.8 MB vs 0.97 MB.
  - Release independent of ciphertexts: yes vs no.
  - Key lifetime: per slot, so after the slot operators erase unreleased ticket seeds (GGM puncturing). A later corruption of t operators therefore does not open past non-included ciphertexts. BTE cannot offer this.
- **Opening cost.** Same as A: t decapsulations per ciphertext, ≈ 68.6k ML-KEM decaps per block.
- **Operator cost.** M keygens per slot (about 0.1 s at ~25 µs each), regenerated on demand from the GGM seed. Senders fetch n eks + paths (≈ 118 KB + 12×32 B × n).
- **What it gives up.**
  - (1) An admission or reservation step and a bounded ticket space.
  - (2) Double assignment of a ticket by a proposer is the "index-copy" attack. It must be prevented by on-chain reservation, or made provable or slashable.
  - (3) A sender's own second ciphertext on the same ticket opens if the first is included.
- Rogue keys, the threshold t and problem (3) (ciphertext linear in n) are untouched.

### (b) A lower bound behind (a)
- Without homomorphism or IBE structure, each operator must reveal Θ(|cover(I)|·λ) bits for an arbitrary included set I.
- The O(1) release of BTE is bought with a long-lived algebraic key.
- Contiguity (FIFO lanes) is the cheap way to make the cover small.

### (c) Lattice HIBE over the ticket tree
- It would remove pre-committed eks and allow random 2^128 tickets.
- But GPV/ABB-style node keys are KBs each and grow with depth. This is essentially what BLT25 and XZC26 do with a long-lived master key, and it is not concrete.

### (d) Sender-assisted release
- Non-inclusion privacy is trivial if the sender alone holds the second share (as with s1 in 2025/2048).
- But it loses guaranteed release, which is the point of threshold release. Rejected.

### Layering summary
- Per-slot keys cannot give non-inclusion privacy, because the release unit must be at most one ciphertext identity.
- The two key shapes that work are:
  - per-(slot, ticket) keys with admission (cheap, post-quantum today, ciphertext-independent, O(cover) release);
  - a long-lived homomorphic or IBE key (O(1) release, ciphertext- or tag-dependent, no forward security).

## What I did not read
- 2026/2087 §5 figures 4–5 in detail, and all of its GGM proofs. Its partial-decryption input set is inferred, not read.
- 2026/2822 proofs (§6 Hyb chain), and Eq. (1) parameters beyond q ≥ 2^k.
- 2025/1254 §5 construction internals, App. B/C, §7 (threshold GPV signatures), §8 KP-ABE route, §9 trilinear.
- 2025/2158 construction §3 and proofs.
- 2024/936 Willow beyond §2/§4/§5.2. I did not check its ZKPoK sizes or the exact security statement of its partial decryption.
- 2025/1384 (Hall-Andersen–Simkin–Wagner, silent threshold from PKE+NIKE, lattice): not batched, not read.
- 2026/2697: PDF unavailable (abstract only; in WANTED.md).
- Primary sources cited but not in this directory: AFP25 (CRYPTO'25 BIBE), CGPP24, BEAT-MEV 2024/1533, BEAST-MEV 2025/1419, ABD+25 2025/2115, FPTX25 TrX, Waters–Wee–Wu sampler, BKP13. The mirror has 2025/1419, 2025/2115 and 2024/1533, but they are pairing-based, so I skipped them.
- 2025/2048 proof lemmas (Theorems 2–4 event split): skimmed only.
- 2026/2919: §5–7 constructions and proofs only skimmed (LE–IPFE details, RNCE variant, ring variant §7.2). I did not check its exact rogue-key or robustness story; the threshold scheme assumes a trusted setup, so there are no rogue keys to check.
- 2026/1452: only §1 and the abstract.
