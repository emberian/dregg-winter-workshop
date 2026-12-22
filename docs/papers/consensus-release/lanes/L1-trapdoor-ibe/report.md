# L1: Is construction B a contribution? Post-quantum threshold IBE for slot keys

Reading lane, 20 December 2026. Tags: [READ] I read it in the source at the location given. [CLAIMED] a source says it and I did not check it. [INFERRED] my own reasoning or arithmetic.

## Verdict

As the outline states it, construction B means "threshold GPV IBE with identity = slot". That is applying an existing scheme. Post-quantum threshold IBEs with concrete parameters are published. Validators extract per identity, statelessly, without seeing ciphertexts. The best is Boudgoust–del Pino–Lapiha–Prest, eprint 2026/021 (PKC 2026 per their parameter repository): 28.5 KB ciphertext and 6.7 KB encryption key at κ = 128 (Table 1). It improves Lapiha–Prest, Asiacrypt 2025. What none of them gives, and what an Ethereum Foundation design post (ethresear.ch, September 2026) says it could not find either, is a post-quantum threshold IBE with all of these: each validator releases its key share in one message, without knowing who the other releasers are, without a trusted dealer, with publicly verifiable shares at n ≈ 100. That combination is open. It is where B can make a contribution: either a research result on one of the open problems below, or a systems result that fits 2026/021's three rounds onto BFT vote phases and measures it.

Two corrections the outline needs:
1. The outline says the partial-trapdoor route (Albrecht et al.) gives "constant-size ciphertexts". It does not. Its ciphertext has 2mt+1 ring elements, linear in the threshold t [READ 2025/367 Fig. 8; 2026/021 §1.3 says the same]. With t = 67, that is tens to hundreds of MB [INFERRED, below].
2. At n = 100, B's advantage over A is real but small. The 2026/021 ciphertext (28.5 KB) is about 4× smaller than A's (≈109 KB). But each validator's release grows from 64 B to roughly 41 KB, and the protocol needs three rounds with an agreed active set [INFERRED sizes; rounds READ].

## Routes

### R1. Boudgoust, del Pino, Lapiha, Prest, "IND-CCA Lattice Threshold KEM under 30 KiB", eprint 2026/021 (closest existing work)
- What it gives: a threshold IBE (TIBE). The paper uses it inside a BCHK+ transform to get a threshold KEM. The TIBE on its own is what we need: identity → key extraction, ciphertext independent of N. Base IBE: CHKP's random-oracle HIBE ("ROHIBE"), with F_id = [1 a b H_id(id)] [READ §1.1 items 1–2, Alg. 9]. Key extraction uses noise flooding with a Plover-style trapdoor, not Gaussian sampling [READ §1.1, §3].
- Rounds: three. Round 0 sends a commitment Hcmt(w_i), round 1 reveals w_i, round 2 sends z_i = p_i + c0·s_i [READ Alg. 10–12]. Round 0 already depends on the identity, because w_i = [1 a b H_id(id)]·p_i [READ Alg. 10 line 2]. Rounds 0–1 carry fresh Gaussian masks, not key material [INFERRED from Alg. 10–11]. So they could run before finality, with z_i released after it.
- Must releasers know each other? Yes. Every algorithm takes the active set act, and round 2 checks every co-releaser's commitment [READ Alg. 12 line 1, Alg. 3 VandRecover(…, act)].
- Setup trust: trusted dealer. "Tailored to a trusted setup" [READ §5, Def. 12]; Setup runs KG then Share [READ Alg. 6]. They name no DKG.
- Security: selective-ID IND, static corruptions, ROM. Adaptive corruptions with robustness is left as future work [READ §5, end]. Assumptions: Hint-RLWE, RLWE, NTRU [READ §7, Eq. 30–31]. Total extraction sessions are bounded by Q = 2^46 (non-robust) or 2^24 (robust) [READ Table 1].
- Robustness and verifiable shares: the robust variant uses Vandermonde secret sharing (from Hermine). With it, ShareVerify checks each z_i against a public per-party key: an equality check plus a norm bound [READ Alg. 13, §1.1 "Obtaining share robustness"]. The robust rows of Table 1 cap N at 32. The non-robust rows allow N ≤ p−2 [READ Table 1].
- Concrete sizes, κ = 128 [READ Table 1]: non-robust: d = 2048, q ≈ 2^50, |ek| = 6,688 B, |ct| = 28,544 B. Robust (N ≤ 32): |ek| = 8,224 B, |ct| = 30,368 B. The caption says the sets "support any T ≤ N" [READ]. q scales as d^{3/2} κ √(QT) [READ Eq. 38], so going from T = 32 to T = 67 adds about half a bit to log q [INFERRED].
- Per-validator release share: not stated in the paper. I estimate about 41 KB per slot: w_i ∈ R_q is 12.8 KB, z_i has three nonzero ring elements at about 28 KB, plus a 32 B commitment. At t = 67 that is about 2.7 MB of release data per finalized slot [INFERRED, scripts/sizes.py].
- Public parameters: |ek| as above, plus per-party verification keys (pek) in the robust variant [READ Alg. 5, 13].

### R2. Lapiha, Prest, "A Lattice-Based IND-CCA Threshold KEM from the BCHK+ Transform", Asiacrypt 2025 (paperbin 2025-lapiha-prest-…-2025-1958.txt)
- Gives: the first lattice TIBE with sizes "essentially constant in T". ABB-style F_vk = [A0 | A1 + E(vk)G | A2], with Plover-style flooding [READ §1.2, §4.2].
- Rounds: 3, with an agreed act and pairwise mask seeds [READ Table 1; Fig. 5 Alg. 5–7]. Not robust [READ §1.3].
- Setup: trusted ("have a trusted setup") [READ §1.3]. Setup Shamir-shares (s_a, e_a) [READ Alg. 1].
- Assumption: Coset-Hint-MLWE (reduced to Hint-MLWE plus trapdoor sampling) and ModNTRU. Selective security [READ abstract, §1.3, §7].
- Sizes: κ = 128, T = 32, Q_Dec = 2^40, q = 2^100, d = 4096: |ek| = 50 KiB, |ct| = 450 KiB [READ Table 2]. Superseded by R1.
- Their §1.2 explains why ABB rather than GPV: with GPV, two keys for the same identity give a short kernel vector of A. ABB's identity column confines that to the identity's own matrix [READ §1.2]. R1 handles the same issue with the H_id(id) column [READ 2026/021 §6].

### R3. Boneh, Laufer, Tas, "Threshold Batch Identity-based Encryption without Epochs", eprint 2025/1254 (local mirror copy, identical to the Wayback copy I read)
- Gives: a lattice batch IBE (CHKP-style [C | A_r | H_ro(r)] plus the WWW24 shifted multi-preimage sampler) and a two-round threshold Gaussian preimage sampler, TGS [READ §5, §6.1]. The same sampler gives threshold GPV signatures [READ §7, added in the 2026-05-23 revision per Oriole footnote 3, CLAIMED].
- Rounds: 2. Round 1 publishes e_i = C·p_i and a row mask m_i. It does not depend on the identity but needs sid and act. Round 2 publishes sbk_i = λ_i T_{C,i} y′ + p_i + m*_i [READ §6.1]. Act must be agreed before round 2: "When used for encrypted mempools, the existing consensus protocol can be used to ensure agreement on act" [READ §2.3]. Oriole notes that the unique sid needs either an extra round or signer state [READ 2026/793 §1].
- Must releasers know each other? Yes. Act enters the masks and the Lagrange coefficients [READ §6.1].
- Setup: trusted dealer. TGS.Setup Shamir-shares T_C and samples all pairwise PRF seeds [READ §6.1].
- Assumption and modulus: LWE in the ROM, selective. For IND security σ_flood = 2^Ω(λ), "a factor of λ increase in the parameter sizes" [READ Thm 5, Remark 3]. Polynomial flooding is enough only for the signature (search) game [READ Remark 3, Thm 7].
- Sizes: asymptotic only. |ct| = (1+m+t+m) log q and |pk| = n(2t+m) log q, with m ≥ 3n⌈log q⌉ over plain Z_q. No ring version and no concrete parameters [READ Thm 2, §5.1, §6.3].
- Use for slots: we need one identity per slot, not a batch. With batch size 1 and the A_r block dropped, the scheme reduces to a threshold CHKP-style IBE. The public SampleLeft splits u = C·sbk + H(r)·v, with v public and bound to the transcript. That split is what removes the transcript-dependent salt that blocks using a threshold hash-and-sign signature directly as an IBE key [INFERRED from §2.2.3, §6.2]. As written in plain LWE with superpolynomial q, the ciphertext is tens of MB (≈69 MB at n_LWE = 4096, log q = 150) [INFERRED, scripts/sizes.py].

### R4. Albrecht, Lai, Lapiha, Woo, "Partial Lattice Trapdoors", eprint 2025/367 (paperbin; ASIACRYPT 2025 per Oriole's bibliography)
- Gives: non-interactive partial preimage sampling, with a GPV-style threshold IBE example [READ §2.6, Fig. 8].
- Rounds: 1 message per releaser. But KGen takes T, the co-releaser set, as input [READ Fig. 8, Remark 3]. "Obliviousness to Collaborators" is listed as open [READ §2.7].
- Same identity, different sets: "If the same message is queried but for different signing sets T1, T2 then we are unable to argue security (and our security experiment forbids it)". For IBE the H(µ, T) fix "does not apply … since the encrypter does not know which set of parties T will be decrypting" [READ §6.4]. In a chain, different validators can see different commit certificates, so different T for the same slot is the normal case [INFERRED].
- Security: "highly-selective" only, meaning all queries are declared up front [READ §6.1 Def. 12, §6.4]. Assumptions: κ-MSIS/κ-MLWE with varying-width hints [READ §1.1, §2.5]. Superpolynomial q for indistinguishability; Remark 1 suggests an elLWE variant from [DKL+23] as a fix but does not formalize it [READ Remark 1, §2.7].
- Setup: trusted ("relies on a trusted setup which is undesirable"; [ENP24] gadgets are suggested) [READ §2.7].
- Sizes: A ∈ R_q^{nt × 2mt}, ciphertext c0 ∈ R_q^{2mt} plus c1, partial key x_j ∈ R^{2mt}. The ciphertext is linear in t and the public key quadratic in t [READ Fig. 2, Fig. 8, §2.7]. No concrete parameters [READ; Lapiha–Prest §1.3 says the same]. My estimate at t = 67, ring degree 1024, module rank 1: ciphertext ≈ 388 MB at log q = 150 or ≈ 28 MB at log q = 40; public key 2–26 GB [INFERRED, scripts/sizes.py]. Also, "Indistinguishability of Reconstructed Preimages" is open: the combined key may reveal T [READ §2.7].

### R5. Bendlin, Krehbiel, Peikert, "How to Share a Lattice Trapdoor", eprint 2013/419 (ACNS 2013)
- Gives: UC-secure threshold trapdoor generation and Gaussian sampling for MP12 trapdoors. This is directly the key extraction of the GPV IBE [READ abstract, §1].
- Rounds: the online phase is non-interactive. Releasers output linear shares of y. The offline phase fills queues indexed by (j ∈ [n], v ∈ Z_q) [READ §3.2.2]. Releasers do not need to know each other: shares reconstruct over Z_q from any h of them [READ §1, §3; ALLW §1.2: "partial pre-image generation in [BKP13] does not require knowledge of the signing set T"].
- Setup: a trusted dealer who precomputes for a fixed number B of future samples, or interactive MPC offline [READ §1, Fig. 4, Appendix A pointer]. The number of operations is bounded by B [READ §3.1].
- Modulus: q = poly(n), because there is one precomputed partial sample per value v ∈ Z_q [READ §2, §3.2.2]. Per-party storage is n·q·B shares of Z_q^m vectors [READ §3.2.2; ALLW §1.2]. That is impractical per slot at any realistic q [INFERRED].
- Note: if you accept a dealer who knows the slots in advance, the trivial scheme is simpler. The dealer extracts sk_slot for every slot and Shamir-shares it [INFERRED]. BKP13 is not better than that for us.

### R6. Kavousi, Seres, eprint 2025/443 (scratchpad copy)
- Gives: homomorphic signature-based witness encryption, with a GPV-based LWE scheme and an RLWE packing scheme [READ abstract, Fig. 3, §6].
- Threshold: "orthogonal … and abstracted away" [READ footnote 1, line 113]. Their "Thresholdizing HSWE" paragraph proposes a DKG for BLS only. The lattice scheme assumes a single holder of the GPV master trapdoor [READ Fig. 3 Setup, "Thresholdizing HSWE" paragraph].
- Sizes: asymptotic only (Table 1). Their benchmarks are BLS and pairing runs; the lattice benchmarks report timings only, with no parameter set [READ Table 1, §Evaluation].

### R7. Other threshold lattice work relevant to setup and rounds
- Espitau, Niot, Prest, "Flood and Submerse", eprint 2024/959 (CRYPTO 2024). A robust DKG for Plover-type keys (an RLWE sample b = β − (a·s + e) with a short shared secret), using verifiable short secret sharing over broadcast [READ abstract, §2, Table 2]. Example: κ = 128, T = 16, N = 3T, q ≈ 2^50; round-1 DKG traffic 56T kB per party [READ Table 2]. R1's and R2's master keys have this same Plover shape [READ 2026/021 Eq. 6; Lapiha–Prest Eq. 6]. So an ENP24-style DKG is a plausible replacement for their trusted dealer. Whether its share format is compatible with R1's Vandermonde sharing is unproven [INFERRED].
- Jiang, Wee, Zhu, "Oriole", eprint 2026/793. An adaptively secure, partially non-interactive threshold GPV (hash-and-sign) signature: 1 offline + 1 online round. Concrete parameters at κ = 128, N = 1024: signature 160 KB, pk 1.92 MB, 214 KB per signer [READ Fig. 1, Fig. 12]. It assumes an ideal DKG [READ §2]. The target is H1(µ, salt), with the salt derived from the first-round transcript [READ §2]. So an Oriole signature on the slot is not an IBE key for a fixed target. It would need the same split trick as R3 [INFERRED].
- 2026/2919, "Adaptively Secure Batched IBE from LWE": epoch-based BIBE, with a threshold version through threshold FHE; "one round … after a trusted setup and agreement on" the set [READ abstract, §1 lines 181, 268]. It states as its Open Problem 2 a one-round threshold lattice BIBE without larger ciphertexts or preprocessing [READ §1]. Not read beyond the introduction.
- Non-threshold reference points: DLP14 IBE ciphertext 3,750 B; ModFalcon-based IBE (eprint 2025/2143) 6,272 B [READ 2025/2143 Table 3]. Thresholdizing costs R1 about 5–8× in ciphertext size [INFERRED].

## What remains open for B, as research problems (assuming R1 as the base)

1. **One-message release without knowing the co-releasers.** Can a validator emit its release share for slot id in one message (ideally inside its precommit), with any t shares combining publicly, and without knowing act? R1 needs 3 rounds and act. R4 needs act and cannot prove security when two different sets release the same identity. R5 needs per-use dealer material. Candidate tools named in the sources: short-coefficient sharing (Vandermonde/Hermine, subtractive sets [AL21]), or ALLW's suggestion of moving the sharing from the image space to the preimage space [READ 2025/367 §2.7].
2. **Fitting the rounds onto BFT phases.** R1's rounds 0 and 1 carry no key material, so they can ride in prevote and precommit for the proposed outcome X, with z_i sent after commit [INFERRED]. Open: how act is agreed (for example the precommit set recorded in the next block's commit certificate, which costs one block of latency), and what happens when one member of act withholds z_i. In the non-robust variant a single abstainer blocks combination and cannot be identified. Release liveness is then weaker than finality liveness [INFERRED].
3. **Dealer-free setup at n ≈ 100 for this key shape.** Combine an ENP24-style DKG (R7) with R1's sharing, and prove the composition, including resharing when the validator set rotates.
4. **Verifiable shares as slashing evidence beyond N = 32.** The outline's accountability claim (an early or two-outcome release share is self-proving evidence) needs ShareVerify. R1 provides it only in the robust variant, which is capped at N ≤ 32 [READ Table 1]. With n = 100 one would need a sampled committee of at most 32 or new parameters. The non-robust variant's individual z_i is not publicly verifiable on its own [INFERRED from Alg. 12–13].
5. **Adaptive security and adaptive identities.** R1 is selective-ID with static corruption [READ]. Slot identities (t, X, blockhash) are chosen adaptively by the protocol, and validators can be bribed adaptively.
6. **Bounded queries and key lifetime.** R1's proof covers Q ≤ 2^46 extraction sessions per master key [READ Table 1]. That is ample for one slot per block, but every failed or retried session counts too. Tie key rotation to epochs and count retries [INFERRED].
7. **Polynomial modulus.** This is solved on R1's route via Hint-RLWE (q ≈ 2^50). It is still open on the R3 and R4 routes, which need superpolynomial q for IND [READ BLT Remark 3; ALLW Remark 1].

## Size comparison at n = 100, t = 67 (scripts/sizes.py, output in sizes-output.txt)

| | ciphertext | release per validator per slot | release per slot (t shares) | rounds | setup |
|---|---|---|---|---|---|
| A (ML-KEM-768 + Shamir) | ≈109 KB [INFERRED: 100 × 1088 B] | 64 B seed | ≈4.3 KB | 1 (in vote) | none (per-validator keys) |
| R1, 2026/021 non-robust | 28.5 KB [READ] | ≈41 KB [INFERRED] | ≈2.7 MB [INFERRED] | 3, act needed | trusted dealer |
| R4, ALLW | ≈28–388 MB [INFERRED] | ≈14–52 MB [INFERRED] | — | 1, T needed | trusted |
| R3, BLT batch size 1, plain LWE | ≈69 MB [INFERRED] | ≈69 MB over 2 rounds [INFERRED] | — | 2, act needed | trusted dealer |

Crossovers [INFERRED]: R1's ciphertext beats A's above n ≈ 26. Counting all bytes at n = 100, R1 beats A once a slot carries more than about 34 ciphertexts.

## What I did not read
- BLT 2025/1254: the security proofs (§5.2, §6.3 hybrids after Hybrid 2, §7 beyond Hybrid 4) and Appendices A–C.
- WWW24 (2024/1401, mirror copy; the Wayback copy is a different revision): abstract and introduction only. It is needed for batching, not for one identity per slot.
- ALLW 2025/367: proofs in §5.3–5.6 and the appendices.
- 2026/021: the security proof (§5 hybrids), Lemmas 13–14, and §6. I did not run their parameter script (github.com/amber-tkem/pkc-2026-parameter-sets).
- Lapiha–Prest: the proofs and appendices.
- Oriole 2026/793: only §1–2 and the parameter section.
- ENP24 2024/959: only the introduction, the technical overview headers and Table 2.
- 2026/2919: introduction only. 2026/1547 (silent threshold encryption from lattices): abstract only.
- Not read at all: Hermine (the source of Vandermonde secret sharing), Xiong–Zhang–Chen (lattice BIBE, plain model), Gong–Waters–Wee–Wu, Das et al. (EUROCRYPT 2026 lattice threshold traitor tracing) and Canard–Papon–Phan 2026/1965 (lattice threshold traitor tracing with public tracing; relevant to the accountability lane), arXiv 2602.04238 (PQ identity-based TLS with threshold extraction, likely BKP13-based, unverified), and Kavousi's NIST WPEC 2026 slides.
- Sources: 2025/367, Lapiha–Prest and Kavousi–Seres came from paperbin or the scratchpad. 2025/1254, 2013/419, 2024/1401, 2026/793, 2026/021 and 2026/1547 were fetched from web.archive.org before I learned of the local mirror. The 2025/1254 copy matches the mirror; for 2026/021 I compared the first 200 lines with the mirror and they match. 2024/959, 2026/2919, 2025/2143, 2025/872, 2026/2053 and 2026/1965 came from the local mirror. Could not fetch: none.

## The cold reviewer's question

"Is there already a published post-quantum threshold IBE with stateless, non-interactive per-identity key release and concrete parameters? Name it or show the search that failed."

Answer: partly yes, and the gap is precise.
- Stateless per-identity release with concrete parameters exists. Boudgoust–del Pino–Lapiha–Prest, eprint 2026/021, gives κ = 128, |ct| = 28,544 B and |ek| = 6,688 B. Before it, Lapiha–Prest (Asiacrypt 2025) gave 450 KiB. Validators need only the identity, never the ciphertext. The extraction is not non-interactive: it is a three-round protocol with an agreed active set and a trusted dealer.
- Non-interactive release exists without concrete parameters and with blocking limits: ALLW 2025/367 (needs T, ciphertext O(t), public key O(t²), highly-selective security, trusted setup) and BKP13 (bounded number of uses, dealer precomputation of n·q·B shares, polynomial q).
- I found no paper with all four: post-quantum, one message per releaser, oblivious of co-releasers, concrete parameters. Searches: Kagi, 8 queries, in search/kagi.txt: "post-quantum threshold identity-based encryption lattice non-interactive key extraction"; "post-quantum timelock encryption drand tlock lattice replacement"; "lattice signature-based witness encryption threshold committee post-quantum McFly"; "Flood and Submerse …"; "eprint 2026 threshold lattice IBE identity key extraction distributed trapdoor polynomial modulus"; "post-quantum encrypted mempool lattice threshold IBE block finality"; "post-quantum signature-based witness encryption lattice threshold committee encrypt to future"; "threshold identity-based encryption lattice validators consensus votes key release post-quantum 2026". I also followed the reference lists of 2025/1254, 2026/021 and 2026/2919.
- The search also found independent confirmation. ethresear.ch topic 26040, "Towards Encrypted Mempools from Threshold IBE without Batching" (G. Herold, 18 September 2026), sketches the same pattern: identity = blockhash of a block, so the identity is bound to one fork, and the committee releases shares of sk_id after a consensus step. It requires post-quantum security and "each party P_i to produce a partial decryption … without interacting with the other P_j's". It states: "we know of no threshold IBE scheme that meets our requirements — post-quantum security in particular" [READ, post body]. One follow-up post in that thread, "Blind Simultaneous Release", addresses refusal to release; it belongs to the accountability lane.
- Consequence for novelty: B's novelty cannot be the primitive. It can be (a) closing problem 1 or problem 3 above, (b) the mapping onto BFT vote phases with its liveness and evidence analysis (problems 2 and 4), or (c) the consensus-outcome identity binding. For (c), the ethresear sketch is close prior design work and must be cited.

## Files
- Report: <scratch>
- Paper texts: <scratch>
- Size arithmetic: <scratch> and …/sizes-output.txt
- Search log: <scratch>
