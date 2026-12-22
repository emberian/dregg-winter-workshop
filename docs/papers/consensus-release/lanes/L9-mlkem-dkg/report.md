# Exact, dealer-free ML-KEM-768 key generation by honest-majority MPC (packed and unpacked)

L9, 20 December 2026. Design lane for the consensus-release paper. Tags: [READ source §] = I read it in that source; [CLAIMED] = stated from memory or by others, not checked by me; [INFERRED] = my own derivation or arithmetic. Arithmetic is in `scripts/` (run with `python3 -I`; outputs saved as `*.out`).

## 0. Verdict

- Feasible, and cheap in the right form [INFERRED §5]. Exact FIPS 203 ML-KEM-768 key pairs come out of an honest-majority MPC over GF(3329). Each of the 6,400 random bits per key costs one squaring and one opening. Everything else (CBD sums, NTT, t̂ = Â∘ŝ + ê) is linear. Senders run stock Encaps. After release, anyone runs stock Decaps.
- The technique is not new. Rotaru–Smart–Tanguy–Vercauteren–Wood (eprint 2019/1300) generate exact BGV keys this way, with dishonest-majority MPC. The Zama threshold-FHE specification (Bootland et al., eprint 2025/699) generates exact FHE keys this way with robust honest-majority MPC [READ both, §1 below]. What is new is the application: I found no work that generates *FIPS 203* keys this way [READ/INFERRED §1].
- Cost per validator per key, active security with abort [INFERRED, `scripts/cost.py`]:
  - unpacked: about 100 kB at every n;
  - packed: about 11 kB at n = 100 (ℓ = 12) and 0.8 kB at n = 2000 (ℓ = 223).
  - The naive TSKE dealing costs 220 kB at n = 100 and 4.4 MB at n = 2000.
- The catch is in the thresholds. Packing cannot be had for free at n = 3f + 1. You pay for it in exactly one of three places:
  - generation liveness (my recommendation);
  - privacy below the safety bound (not acceptable);
  - a corruption bound below the chain's.

  Section 4 quantifies each. The answer to the cold reviewer is in §7.

## 1. Prior art

### 1.1 Exact-distribution distributed lattice key generation (the technique)

- **Rotaru, Smart, Tanguy, Vercauteren, Wood, "Actively Secure Setup for SPDZ", eprint 2019/1300** [READ in full].
  - They generate BGV keys whose distribution is "exactly the same … as the ideal trusted setup does", except that the Hamming weight of the secret is expected rather than exact [READ §1]. With binomial secrets the distribution is exact [READ §4.2, §6.2].
  - Random bits come from the "standard" square-root trick, Fig. 4: input random x, open x², take z = √(x²) in [0, p/2), and set b = (x/z + 1)/2. One secure multiplication per bit. They cite [10] = Damgård–Keller–Larraia–Pastro–Scholl–Smart, ESORICS 2013 [READ §3].
  - CBD samples are linear combinations of bits (Fig. 9). FFT/NTT is linear, so it is free in an LSSS engine [READ §2.2, §5].
  - They need daBits only because BGV uses two primes p0, p1, and the same bit must exist in both engines (Fig. 6, which relies on a subset-sum assumption) [READ §3]. **ML-KEM has one prime, 3329, so daBits are unnecessary** [INFERRED].
  - The MPC is dishonest-majority MASCOT with O(n²) cost. The paper reports 5 min 08 s for 2 parties, rising to 2 h 11 min for 5 parties with a 128-bit plaintext modulus (Table 6) [READ §6].
  - Security: UC against a static active adversary corrupting n − 1 parties (Thm 5.1) [READ].
- **Bootland, Cong, Demmler, Frederiksen, Libert, Orfila, Rotaru, Smart, Tanguy, Tap, Walter, "Threshold (fully) homomorphic encryption", eprint 2025/699** [READ §§1–2.3, 7.1.5, 9.6.14 only].
  - Robust threshold key generation for BGV, BFV and TFHE uses a generic MPC "to enable the resulting FHE keys to have as close a noise distribution as possible to the non-threshold versions" [READ §2.3].
  - Corruption bounds: t < n/3 in the small-t profile. In the large-t profile, the offline phase needs t < n/4 and a synchronous network [READ §1].
  - The random-bit method for an odd prime is the square-root trick, attributed to [DKL+13] (Fig. 38) [READ §7.1.5.3].
  - BGV/BFV key generation needs 458,752 triples (Table 17) [READ §9.6.14].
  - **This is the closest prior art for "robust honest-majority MPC that outputs exact lattice keys". The paper must cite it.**
- **Min, Hanrot, Park, Passelègue, Stehlé, eprint 2025/2057** [READ abstract]: distributed key generation of exact sparse-ternary CKKS keys. A homomorphic sampler is evaluated under a first, dense threshold key. This is a different technique with the same goal.

### 1.2 Distributed ML-KEM / Kyber specifically

- **Ta, Liu, Chau, Wang, eprint 2026/2220** [READ §§1–7, App. C–D; proofs not read].
  - A trusted dealer shares an existing key: "a trusted dealer parses the key and distributes coefficientwise arithmetic Shamir secret shares" (§6.1.1). Preprocessing is also trusted (§8.1.1).
  - Security is semi-honest and static only [READ §1.2]. "Malicious security, robustness, adaptive corruption, proactive refresh, or dealerless preprocessing are not covered" [READ App. B end].
  - Decapsulation runs inside MPC in 145 / 217 / 289 rounds for ML-KEM-512/768/1024 (Table 1) [READ].
  - Its only key-generation content is the observation that Kyber key generation is linear after sampling [READ §3.2.1].
- **confium-tc-ml-kem** (Rust crate; docs.rs module pages and GitHub issues #374, #483, #489) [READ].
  - #374 shipped dealer sharing of the "dk seed" [READ issue comment].
  - `dkg_dealerless` (#483): each party samples a local (s_i, e_i) from CBD_η1 and Shamir-shares it over R_3329. Shares are checked with "Module-LWE Feldman commitments C_{i,m} = Â·a_{i,m} + b_{i,m}". The key is s = Σ_i s_i.
  - Its caveat, verbatim: "key-noise variance scales linearly with N. For small threshold quorums (N ≤ 5) … succeed with overwhelming probability; large rosters would instead sample narrower per-party noise or run MPC CBD during keygen." So "MPC CBD during keygen", which is this design, is named there as future work [READ docs.rs `dkg_dealerless`].
  - #489 is about ML-DSA DKG and a SPDZ GF(2^64) MAC layer for MPC decapsulation, not about key distribution [READ issue body].
- **lib-q-threshold-kem-lattice** (docs.rs README of 0.0.11; 0.0.12 failed to build) [READ].
  - It abandoned ML-KEM: its trusted-dealer ML-KEM crate "was withdrawn … as unfixable".
  - The replacement is a dual-Regev KEM with q ≈ 2^48 and flooding noise. It is not FIPS 203 compatible.
- **Renisha–Rudra, Mathematics 13(21):3429 (2025)** [READ §§1–3.4, §5 via HTML].
  - Parties sample Gaussian s_i, e_i and add noise to Shamir shares: "y_{i,j} = f_i(j) + e_{i,j}" (§3.2.2). They sum contributions (§3.2.4).
  - A "group seed" is defined as H(r_1‖…‖r_n), followed by Kyber.KeyGen(s_grp) (§3.3–3.4). The paper does not say how H or KeyGen are evaluated on secret inputs.
  - Not an exact-distribution construction. Evaluated for 3–20 parties.
- **Masked CBD sampling** [READ intro and CBD sampling paragraphs only].
  - Schneider–Paglialonga–Oder–Güneysu (eprint 2019/910) and Heinz et al. (eprint 2022/058) mask the *seeded* sampler: masked SHAKE, then a bitsliced a0 + a1 − b0 − b1 on Boolean shares, then a B2A conversion mod q (2022/058 §3.2.1; 2019/910 Alg. 1–3, O(n² log k)).
  - These are the gadgets an MPC would need to reproduce FIPS 203 KeyGen *from a shared seed d* (see §3.3). The design here skips the seed and the B2A step: bits are born arithmetic in GF(3329) [INFERRED].
- **Local mirror scan** [INFERRED]. I scanned the first pages of all 2,302 (2025) + 3,044 (2026) PDFs in the local ePrint mirror for Kyber/ML-KEM together with threshold/distributed/MPC/dealer terms (`titles/`). The only ML-KEM threshold paper is 2026/2220. The lattice DKGs found are:
  - 2025/1946 (LADKG, asynchronous verifiable short secret sharing): summed contributions [READ abstract];
  - 2026/1854 (NTRU DKG);
  - 2025/2057 (CKKS).

  **I found no prior exact, dealer-free generation of FIPS 203 keys** [INFERRED; limited to the mirror and the root's web searches].

## 2. The protocol

### 2.1 Setting and parameters

- There are n validators. f = ⌊(n − 1)/3⌋ is the chain's Byzantine bound.
- Field F = GF(3329). It is prime, and 3329 ≡ 1 mod 4 [INFERRED `scripts/sqrt_bits.py`].
- Packed Shamir sharing [READ TurboPack eprint 2022/1316 §2.1]:
  - ℓ secrets sit at fixed points β_1..β_ℓ; validator j's share is the value at α_j.
  - A degree-D packed sharing is reconstructed from D + 1 shares, and "any D − ℓ + 1 shares are independent of the secrets".
  - All n + ℓ points must be distinct and nonzero, so **n + ℓ ≤ 3328**. Unpacked means ℓ = 1.
- Privacy target t = f, which gives D = f + ℓ − 1 (the privacy-first choice of §4).
- Channels: pairwise authenticated and confidential (an ML-KEM handshake plus AEAD), with the chain as broadcast. Generation is synchronous (rounds with timeouts).
- Data layout (one key per packed sharing, so that a key is released on its own) [INFERRED]:
  - Coefficient i of s (or of e) lives in block ⌊i/ℓ⌋, slot i mod ℓ.
  - For each block there are 4 bit-sharings x_{b,0..3}, one per CBD bit. Coefficient i takes its 4 bits from the same slot of the 4 sharings, so the CBD sum is a sharing-level linear combination with *scalar* coefficients, which is local.
  - z is 32 bytes in blocks of ℓ bytes, with 8 bit-sharings per block.
  - Total: 4·⌈1536/ℓ⌉ + 8·⌈32/ℓ⌉ bit-sharings, which is 6,400 bits per key when ℓ = 1.

### 2.2 Preprocessing (input-independent, batched over many keys)

1. **Random packed sharings via hyper-invertible matrices.**
   - Each validator deals random packed sharings. Applying an n × n hyper-invertible matrix to the n dealt sharings yields n − t uniformly random sharings, plus t used to check the dealers' consistency.
   - I know this method (Beerliová-Trubíniová–Hirt, TCC 2008) only through the summaries in 2026/3231 §1.2 and TurboPack §1.2 [CLAIMED; I did not read BH08].
   - Cost per output sharing: n(n − 1)/(n − t) elements in total [INFERRED from the dealing pattern].
   - The batch needs four kinds of sharings:
     - (a) [x]_D, random;
     - (b) [o]_{2D}, degree 2D with zero slots, to mask product openings;
     - (c) double sharings ([r]_{D+ℓ−1}, [r]_D), for degree reduction;
     - (d) transform pairs ([ρ]_in, [L(ρ)]_out) for the public linear map L(s, e) = t̂ (GPS22 "sharing transformation": "arbitrary linear maps on the secrets of (packed) secret sharing schemes", O(n) elements per transformation [READ eprint 2022/831 abstract, §1]).
   - Each dealer deals both halves of each pair (d). Dealing is linear, so pairs remain consistent after HIM extraction. A dealer's pair consistency is checked by opening random linear combinations against a sacrificed pair. Each check has soundness 1/3329, so either take challenges from an extension field F_{3329^11} or use 11 checks [INFERRED].
2. **Matrix seed ρ per key.** Three options, each sound in the ROM model of ExpandA [INFERRED]:
   - 256 MPC random bits opened one batch ahead. These cannot be biased except by an abort, and an abort costs the aborter its seat (§2.5).
   - H(chain beacon, key id). A biasable beacon gives the adversary a choice among polynomially many uniform Â, costing a union-bound factor.
   - H(previously released dk). Released keys are exact MPC output and nobody can bias them. f + 1 colluders can *predict* such a beacon early, but cannot bias it.

   ρ must be fixed before the pairs (d) are dealt, because L depends on Â = ExpandA(ρ).

### 2.3 Online key generation (per batch)

1. **Bits (square-and-open).**
   - Compute [x]_D * [x]_D + [o]_{2D} locally (degree 2D).
   - Send the shares to a rotating "king", who reconstructs the ℓ values y = x² and broadcasts them. 2(n − 1) elements per packed sharing [INFERRED].
   - The opened polynomial is uniform apart from its slots, because the mask is uniform among degree-2D sharings with zero slots. Without the mask, the opened product polynomial would reveal p_x up to sign, and then a single share would reveal the bit [INFERRED].
   - Look up the canonical root c_p = √y_p ∈ [1, 1664] in a 1664-entry table.
   - Set [b] = (c⁻¹ ⊙ [x] + 1)/2. Multiplying by a public vector is local, and the degree rises to D + ℓ − 1 ("multiplication-friendly" when the result degree is ≤ n − 1) [READ TurboPack §2.1]. When ℓ = 1, this is ordinary local division.
   - Exactness, checked exhaustively in `scripts/sqrt_bits.py` [INFERRED]: over x ∈ F*, b takes the values 0 and 1 exactly 1664 times each. Every opened y is consistent with both bit values. Four bits give exactly CBD_2 = {1/16, 1/4, 3/8, 1/4, 1/16}.
   - The case x = 0 occurs about 1.92 times per key (6400/3329). Such a slot is replaced by the same slot of a spare bit-sharing, using a local unit-vector product. About 3 spare sharings per key suffice when ℓ > 1. Unpacked, any spare bit works [INFERRED].
2. **CBD and z.**
   - [s_b] = [x_{b,0}'] + [x_{b,1}'] − [x_{b,2}'] − [x_{b,3}'], where x' denotes the bit sharings, and the same for e.
   - [z_bytes] = Σ_i 2^i [z-bit_i].
   - All local.
3. **Degree reduction for the stored sharings (s and z only).**
   - Open [s] − [r]_{D+ℓ−1} via the king, and set [s]_D = [r]_D + (opened value). This is a DN07-style step [CLAIMED; DN07 not read; cost structure from TurboPack §1.2].
   - e is never stored.
4. **Verification, before anything key-dependent is opened.**
   - A batched check that every opened y is really x², and that the kings did not equivocate.
   - TurboPack reports that [CGH+18] gives active security with abort at about 2× the passive cost. Distributed ZK [BBCG+19] makes the overhead "negligible" [READ TurboPack §1.1–1.2]. I budget 2×.
   - Verifying before opening t̂ avoids selective-abort bias on the key [INFERRED].
5. **Public key.**
   - Unpacked: t̂ = Â∘NTT(s) + NTT(e) is local. Open it robustly by Reed–Solomon decoding; degree t = f ≤ n − 2f − 1 [READ L6 spec Thm 2].
   - Packed: NTT and Â∘ mix slots, so use the pairs. Open w = (s, e) − ρ (uniform), compute L(w) publicly, then open L(w) + [L(ρ)]_out = t̂.
   - In both cases, check the king's t̂ by an all-to-all robust opening of a few random linear combinations of t̂. This costs O(n²) per batch, not per key [INFERRED].
   - ek = ByteEncode12(t̂) ‖ ρ. Commit to a batch's eks on chain under one Merkle root. Senders fetch ek and its path.
6. **Store and erase.** Keep only the shares of [s]_D and [z]_D. Erase x, the bits, the e-shares, masks, pairs and opened intermediates. FIPS 203 has the same "destruction of intermediate values" rule [READ FIPS 203 §3.3].

### 2.4 Release (in the finalizing vote)

1. Validator j's vote for outcome X at round r carries its ⌈768/ℓ⌉ + ⌈32/ℓ⌉ shares: 1,200 B unpacked, 100.5 B at ℓ = 12, 7.5 B at ℓ = 223 [INFERRED `cost.py`].
2. Combine:
   - Decode all blocks jointly by Reed–Solomon, with one error locator because a validator lies on all its shares or on none.
   - Compute s and z, then ŝ = NTT(s), and dk = ByteEncode12(ŝ) ‖ ek ‖ H(ek) ‖ z.
3. KeyValid, stronger than FIPS 203's checks [INFERRED]: every coefficient of s, and of e := NTT⁻¹(t̂ − Â∘ŝ), lies in [−2, 2].
   - The valid key is unique with overwhelming probability. The expected number of other pairs in [−2, 2]^1536 consistent with (Â, t̂) is 5^1536 / 3329^768 ≈ 2^−5423.
4. Decoding radius [INFERRED]:
   - Unique decoding corrects e wrong shares when 2e ≤ n − D − 1.
   - With D = f + ℓ − 1 at n = 3f + 1, that is f + 1 − ℓ/2 wrong shares.
   - Beyond that, Guruswami–Sudan list decoding plus KeyValid recovers the key whenever (n − f)² > n·D [CLAIMED GS bound from memory]. Run GS on a random F_{3329^11}-linear combination of the blocks, with the challenge hashed from the received shares, then interpolate each block from the agreement set. This holds for n = 100, ℓ = 12 and for n = 2000, ℓ = 223, but not for ℓ ≥ 17 at n = 100 (`cost.out`).
   - After reconstruction every wrong share is provably wrong, and it is signed, so it is slashable evidence.
5. Stock FIPS 203 Decaps (Alg. 21) on every ciphertext for the slot.

### 2.5 Faults, aborts, batches, pools, validator-set changes

- **Abort with identification.**
  - A failed verification leads to dispute resolution: player elimination or dispute control [CLAIMED; Hirt et al. and BH06 not read; 2026/3231 §1.2–1.3 describes both].
  - 2026/3231 gives a constant-round batched elimination ("PEiP") for preprocessing at t < n/4 [READ §1.2].
  - Each elimination removes at least one Byzantine validator. At most f re-runs of a batch are possible, and keys are generated well ahead, so re-runs only delay pool refills [INFERRED].
- **Rounds per batch** [INFERRED]:
  - 1 for dealing, 1 for the HIM check;
  - 2 for square-and-open;
  - 2 for degree reduction (in parallel with opening w);
  - about 3 for verification (coin flip, combination, check);
  - 2 for opening t̂.

  That is about 11–12 rounds. At 100–200 ms per round, a batch takes about 1–2.5 s regardless of batch size.
- **Key pools.** During epoch E, the epoch-(E + 1) set generates keys for every (slot, outcome) of epoch E + 1. This requires the next set to be fixed one epoch ahead [INFERRED].
- **Validator-set change mid-horizon (resharing)** [INFERRED]:
  - If senders have already encrypted to slots beyond the current set's tenure, the old set must reshare the unreleased keys.
  - Each old holder j deals a fresh degree-D′ packed sharing of its Lagrange-weighted contribution to the new set, (Λ_{1,j}·sh_j, …, Λ_{ℓ,j}·sh_j). The new holders sum these.
  - The dealings must be checked against the old shares, which are not committed. Use HIM-style consistency checks or error-correcting reconstruction over all old holders.
  - Rough cost: (D + 1)·n′·⌈800/ℓ⌉ elements per key, of the same order as one generation.
  - Regenerating instead is impossible once senders have used ek.
- **Proactive refresh.**
  - Add a random zero-slot packed sharing to every stored sharing. Cost: about 1.5n·⌈800/ℓ⌉ elements per key per refresh, which is about 150 B per validator at n = 100, ℓ = 12 [INFERRED].
  - Also erase the shares of outcomes that can no longer finalize. This is L6's O8 [READ L6 spec §9].

## 3. FIPS 203 compatibility (checked against the standard, local copy of FIPS 203)

### 3.1 Requirements that hold

- **ek format and the encapsulation-key check** [READ §7.2; INFERRED for our ek].
  - ek = ByteEncode12(t̂) ‖ ρ is 384k + 32 = 1184 bytes.
  - The modulus check, test ← ByteEncode12(ByteDecode12(ek[0 : 384k])), passes because every opened t̂ coefficient is a canonical residue in [0, 3328].
  - Encapsulators run Algorithm 20 unchanged.
- **dk format and the decapsulation-key check** [READ §6.1, Alg. 16, §7.3].
  - dk = dkPKE ‖ ek ‖ H(ek) ‖ z is 768k + 96 = 2400 bytes, with dkPKE = ByteEncode12(ŝ).
  - The hash check H(dk[384k : 768k + 32]) = dk[768k + 32 : 768k + 64] passes because the combiner computes H(ek) itself.
  - Decapsulation is Algorithm 21 unchanged, with ciphertext checks on every call.
- **Pair-wise consistency** (§7.1 key-pair check 4) passes: the pair is a correct ML-KEM key pair [INFERRED].
- **Distribution.**
  - FIPS 203 derives (ρ, σ) = G(d‖k) and samples s and e by SamplePolyCBD from PRF(σ, N) [READ Alg. 13]. FIPS's own failure rate, 2^−164.8 for ML-KEM-768 (Table 1), is computed "under the heuristic assumption that hash functions and XOFs behave like uniformly random functions" [READ §3.2, Table 1].
  - Under exactly that model, the FIPS output is ρ uniform, s and e i.i.d. CBD_2, z uniform. That is our output [INFERRED].
  - In the standard model, FIPS keys are pseudorandom images of these ideal keys. Ours are the ideal keys themselves, so no PRF assumption is needed for key generation [INFERRED].

### 3.2 Requirements that do not hold

- **KeyGen conformance (Alg. 19).**
  - FIPS 203 requires KeyGen's randomness to be "generated using an approved RBG" and "performed by the cryptographic module" [READ §3.3].
  - Its notion of equivalent implementations requires "the correct output for every input (where 'input' includes … all randomness)" [READ §3.3].
  - The MPC uses different randomness (validators' RNGs and openings), so it is not an equivalent implementation of Algorithm 19. It is a different key-generation process whose outputs are valid FIPS 203 keys with the ideal distribution [INFERRED].
  - FIPS 203 anticipates keys "received from a trusted third party or other source", and notes that the checks "do not guarantee that the key pair was properly generated" [READ §7.1].
- **No seed (d, z).**
  - The seed-consistency check (§7.1 check 1) is impossible.
  - The key cannot be stored or exchanged in seed form (§3.3 exception 1) [READ].
  - Any consumer that accepts only seed-format private keys cannot import dk [INFERRED; I have not surveyed which ecosystems mandate seed form].
- **"The decapsulation key shall remain private"** (§7.1) is violated after release by design. The security claim covers only the period before release.
- **Getting seed form would cost** [INFERRED from FIPS 203 Alg. 13 and 2026/2220 Table 2, where one Keccak-f[1600] is 38,400 AND gates and 24 rounds]:
  - Running K-PKE.KeyGen(d) inside MPC on a shared d takes 7 Keccak permutations: 1 for G, then 6 for PRF_η1, each with 128-byte output, which is ≤ the 136-byte rate.
  - That is about 269,000 Boolean ANDs (about 42 times the 6,400 squarings), at depth 48 or more, plus a B2A conversion for 6,144 bits.
  - The reward: the release becomes (d, z), 64 bytes, the same as Construction A's release.

## 4. Security argument, and the catch quantified

### 4.1 Ideal functionality and simulation (static corruption)

- **F_KG.**
  - Sample ρ, s, e, z from the ideal FIPS distribution, compute ek, and send ek to everyone.
  - The adversary chooses its parties' shares of the packed sharings of (s, z). F_KG completes the honest shares as a uniformly random degree-D sharing consistent with them.
  - This is possible because any ≤ D − ℓ + 1 = f shares are independent of the secrets [READ TurboPack §2.1 property; functionality shape as in 2019/1300 Fig. 1].
- **The MPC realizes F_KG** [INFERRED, modulo the cited MPC's proof]:
  - Every opened value is one of the following, each distributed independently of the key's secret part:
    - a square y = x², which carries no information about any bit, since b = sign(x/√y) and every y admits both bits (`sqrt_bits.py`);
    - a value masked by a uniform sharing (w, degree reduction, x² + o);
    - t̂ itself.
  - Every sharing held by the corrupted parties has privacy at least f:
    - [x]_D: D − ℓ + 1 = f;
    - [r]_{D+ℓ−1}: D;
    - [o]_{2D}: 2D − ℓ + 1.
  - So the adversary's view is simulatable from ek alone, information-theoretically. The output is exact: x is uniform on F* because at least one honest contribution enters every HIM output, bits are exactly uniform, and CBD and the linear maps are exact.
  - Statistical error comes only from the verification step and the transform-pair checks.
- **Slot secrecy (L6's G-SLOT).**
  - The reduction guesses the challenge slot σ* (loss factor M, the number of slots) and embeds the challenge ek* there.
  - It samples the corrupted shares of σ* uniformly. It generates every other slot itself and answers Release(σ ≠ σ*) honestly; slots are independent.
  - ML-KEM IND-CPA then gives secrecy. IND-CCA gives the non-malleability L6 calls G-NM, because decryption of related ciphertexts happens only after release [READ L6 spec §4.1, §4.4; INFERRED for the reduction].
  - Unlike TSKE, the adversary has no influence on (s, e). The average-case failure rate 2^−164.8 applies as is, and q = 3329 works. L6 had to raise q to 151553 because aligned malicious dealers inflate the key [READ L6 spec §7].
- **Adaptive corruption.**
  - Shares of an unreleased key are information-theoretically hiding up to f. Corrupt(j) is answered by sampling shares consistent with at most f previously revealed ones [INFERRED, as in L6 §5].
  - This needs an adaptively secure MPC with erasures. DIK10 claims "perfect security with guaranteed output delivery in the presence of an active, adaptive adversary corrupting a (1/3 − ε) fraction" [READ eprint 2010/106 abstract].
  - I did not check adaptive security for the HIM/king/verification protocols I cost here. Open.

### 4.2 Thresholds with packing (the catch)

Let D be the degree of the stored packed sharing and of the bit sharings. Four constraints [INFERRED; each is the standard bound with D in place of t]:

- **(C1) Privacy.** Coalitions of ≤ D − ℓ + 1 learn nothing. A coalition of c ∈ (D − ℓ + 1, D] learns c − (D − ℓ + 1) linear functionals per block of ℓ coefficients. A coalition of D + 1 learns the whole key.
- **(C2) Generation liveness.** The honest validators alone must reconstruct degree-2D products, so 2D + 1 ≤ (number of honest validators). With D = t and ℓ = 1 this is the BGW-type bound n ≥ 3t + 1.
- **(C3) Release robustness.** Unique decoding corrects (n − D − 1)/2 wrong shares. GS + KeyValid corrects f whenever (n − f)² > nD.
- **(C4) Field size.** n + ℓ ≤ 3328.

At n = 3f + 1, C1 and C2 cannot both hold at f with ℓ ≥ 2. The three ways to pay (`scripts/cost.py`, `cost.out`):

**(P) Privacy-first: D = f + ℓ − 1 (recommended).**
- Nobody below f + 1 learns anything. f + 1 … f + ℓ − 1 colluders learn a fraction (c − f)/ℓ. f + ℓ recover everything.
- Generation is guaranteed only against n − 2D − 1 = f + 2 − 2ℓ faulty validators:

| n | f | ℓ | learn nothing ≤ | full key at | generation live vs | release unique-decode | GS+KeyValid at f |
|---|---|---|---|---|---|---|---|
| 16 | 5 | 3 | 5 | 8 | 1 | 4 | yes |
| 100 | 33 | 4 | 33 | 37 | 27 | 31 | yes |
| 100 | 33 | 12 | 33 | 45 | 11 | 27 | yes |
| 2000 | 666 | 100 | 666 | 766 | 469 | 617 | yes |
| 2000 | 666 | 223 | 666 | 889 | 223 | 555 | yes |

If more validators than that refuse to take part, the batch falls back to unpacked generation, which is live against f. Silence during generation is attributable in the synchronous model, so it can be slashed like missed votes [INFERRED].

**(U) Unpacked generation, packed storage.**
- Generate at ℓ = 1 (live against f), then convert the 800 released values to packed sharings with transform pairs.
- Generation cost stays at about 105–112 kB per validator per key. Release shrinks to 100 B per vote (n = 100, ℓ = 12) or 7.5 B (n = 2000, ℓ = 223), and GS + KeyValid still decodes f errors (`cost.out` last block).
- Privacy against coalitions corrupted *during* generation stays at f + 1 for the whole key, as in the unpacked case. Against later corruption, with erasure, it is as in (P) [INFERRED].

**(L) Liveness-first: D = f (rejected).**
- Partial leakage starts at f + 2 − ℓ colluders; full recovery at f + 1.
- Crude estimate of when partial leakage becomes decryption (`scripts/leak.py`) [INFERRED]: each leaked functional is treated as a perfect hint removing one dimension (Dachman-Soled–Ducas–Gong–Rossi [CLAIMED]), and primal uSVP with GSA is applied. The script reproduces β = 623 for ML-KEM-768.

| leaked fraction | β | quantum Core-SVP 0.265β |
|---|---|---|
| 1/12 | 562 | 149 |
| 1/3 | 381 | 101 |
| 1/2 | 265 | 70 |
| 2/3 | 153 | 41 |
| 3/4 | 99 | 26 |

- At n = 100, ℓ = 12, the leaked fraction is (c − 22)/12. So 26 colluders bring the key below 128-bit security, and **about 30–31 colluders decrypt early, fewer than the 34 that break safety.**

**(G) Corruption gap: n ≥ 3f′ + 2ℓ − 1, so that privacy and liveness both hold at f′.**
- f′ = ⌊(n − 2ℓ + 1)/3⌋:
  - n = 100: f′ = 25 at ℓ = 12 (chain f = 33);
  - n = 2000: f′ = 518 at ℓ = 223, or 500 at ℓ = 250 (chain f = 666).
- The relation is ℓ ≈ 1.5εn for f′ = n(1/3 − ε), not ℓ ≈ εn as the root's synthesis had it. At ε = 1/12, ℓ ≈ n/8.
- An adversary between f′ and f, which cannot break the chain, can then either decrypt early or stall generation.

Packing does not lower the privacy threshold in (P) or (U). It raises full recovery from f + 1 to f + ℓ, and pays with generation liveness in (P), or with nothing but generation cost in (U).

## 5. Cost model and numbers

Model [INFERRED; all constants are my accounting, except the cited per-gate constants]:
- Each element is 12 bits.
- A HIM random sharing costs n(n − 1)/(n − t) elements in total.
- A king opening costs 2(n − 1).
- Per bit: x, the 2D-mask and one opening. For n = 100 this is about 4.9n, consistent with DN07+GSZ20's 4n offline + 1.5n online per multiplication [READ TurboPack §1].
- Packed extras: degree reduction for s and z, and transform pairs plus two openings for t̂.
- Unpacked extras: one robust opening of t̂.
- Everything is multiplied by 2 for active security with abort.

All traffic is point-to-point; broadcast is used only for disputes.

### 5.1 Per key (one key per slot and outcome)

| n | ℓ | generation per validator | generation network-wide | release sent per validator | release received per validator (n votes) |
|---|---|---|---|---|---|
| 16 | 1 | 95.8 kB | 1.53 MB | 1,200 B | 19.2 kB |
| 16 | 3 | 40.7 kB | 0.65 MB | 400 B | 6.4 kB |
| 100 | 1 | 102.7 kB | 10.3 MB | 1,200 B | 120 kB |
| 100 | 12 | 11.0 kB | 1.10 MB | 100.5 B | 10.1 kB |
| 2000 | 1 | 104.0 kB | 208 MB | 1,200 B | 2,400 kB |
| 2000 | 223 | 0.8 kB | 1.55 MB | 7.5 B | 15.0 kB |

The root estimated roughly 1–1.5 MB network-wide at n = 100 and n = 2000. That matches this model: 1.10 and 1.55 MB [INFERRED]. But those ℓ values come with (P)'s liveness limits (11 and 223 faulty) or (G)'s f′ (25 and 518).

The scale-free part [INFERRED]:
- Even *unpacked*, the cost per validator is constant in n (about 100 kB per key). This comes from HIM batching: the n² dealing is amortized over n − t outputs, so the total is O(n) per multiplication, not the n² of VSS-based DKG.
- What grows with n unpacked is release traffic: n × 1.2 kB received per key.
- Packing divides both by about ℓ.

### 5.2 Per validator per day (7,200 keys/day at 12 s slots; 216,000 at 400 ms; multiply by the outcomes per round)

| n | ℓ | generation, 12 s | generation, 400 ms | release received, 12 s | release received, 400 ms |
|---|---|---|---|---|---|
| 16 | 1 | 0.69 GB (0.06 Mbit/s) | 20.7 GB (1.9 Mbit/s) | 0.14 GB | 4.1 GB |
| 100 | 1 | 0.74 GB | 22.2 GB (2.1 Mbit/s) | 0.86 GB | 26 GB |
| 100 | 12 | 0.08 GB | 2.4 GB (0.22 Mbit/s) | 0.07 GB | 2.2 GB |
| 2000 | 1 | 0.75 GB | 22.5 GB | 17 GB | 518 GB |
| 2000 | 223 | 0.006 GB | 0.17 GB | 0.11 GB | 3.2 GB |

(The release columns are per-key received × keys per day [INFERRED].) On chain, eks cost 1,184 B per key unless committed under per-epoch Merkle roots: 8.5 MB/day at 12 s, 256 MB/day at 400 ms [INFERRED].

### 5.3 Comparison per key

| | n = 16 | n = 100 | n = 2000 |
|---|---|---|---|
| TSKE, naive dealing (n × 2.15 KiB per validator) | 35 kB | 220 kB | 4.4 MB |
| TSKE, ENP24 round 1 (56·T kB per party, T = f + 1) [READ via L6 §9 O1] | 0.34 MB | 1.9 MB | 37 MB |
| MPC ML-KEM, unpacked (per validator) | 96 kB | 103 kB | 104 kB |
| MPC ML-KEM, packed (P) | 41 kB (ℓ = 3) | 11 kB (ℓ = 12) | 0.8 kB (ℓ = 223) |
| Construction A: generation | 0 | 0 | 0 |
| Construction A: ciphertext received per validator, per message | 17 kB | 109 kB | 2.2 MB |
| Construction A: release (sent / received) | 64 B / 1 kB | 64 B / 6.4 kB | 64 B / 128 kB |
| Ciphertext, MPC ML-KEM | 1,088 B + AEAD | 1,088 B + AEAD | 1,088 B + AEAD |
| Ciphertext, TSKE | ≈ 2.7 KiB | ≈ 2.7 KiB | ≈ 2.7 KiB |

TSKE also needs q = 151553, k = 4 (non-standard) and shortness proofs.

Break-even against Construction A, in bytes each validator receives per slot (generation + release vs ciphertexts + release) [INFERRED]:
- n = 100, unpacked: about 2 ciphertexts per slot.
- n = 100, ℓ = 12: about 0.15 ciphertexts per slot.
- n = 2000, ℓ = 223: no break-even. The MPC's total of 15.8 kB is below A's release traffic alone (128 kB received), so the MPC is cheaper even for an empty slot.

L6 compared DKG totals with unreplicated ciphertexts and found a break-even of 200 ciphertexts per slot. That comparison understates A's cost, because every validator receives every on-chain ciphertext.

### 5.4 Rounds and computation [INFERRED]

- About 11–12 rounds per batch (§2.5), independent of batch size.
- Local work per validator per key is about 10^5 field operations at n = 100. The square roots are a 1,664-entry table.
- Kings rotate, so their load averages out. GS decoding runs only when the release is under attack.
- Bandwidth and latency dominate, not CPU.

## 6. Alternatives the root considered weaker

- **Hierarchical sharing, or sampled committees.**
  - An exact distribution needs the whole key sampled inside one MPC. Summing group contributions reproduces the sum-of-CBD problem that confium and TSKE have.
  - A random committee running the MPC holds only with probability, and only against static corruption.
  - At n = 2000 with f = 666, a 200-member committee has at least 1/3 corrupted members with probability 0.50. With f = 500 the probability is 2.8 × 10^−3; with f = 400 it is 1.5 × 10^−6 (`scripts/committee.out`).
  - An adaptive adversary corrupts the committee directly, so about c/3 validators suffice. Weaker on both counts [INFERRED].
- **Pseudorandom secret sharing (C(n, t) keys).**
  - Each party holds C(n − 1, t) PRF keys: 3,003 at n = 16, and 2 × 10^26 at n = 100 (`committee.out`).
  - At n = 16 it is usable. Random sharings and zero masks become local, leaving only openings, about 40% of the unpacked cost. Security becomes computational (a PRF).
  - 2025/699's small-t profile and 2026/3231's first protocol use it [READ 2026/3231 §1.1; 2025/699 §2.1].
  - Fine for small committees; it does not scale.
- **Aggregatable PVSS.**
  - Aggregation adds the dealers' secrets, so the key is a sum of CBD samples: the wrong distribution, for the same reason as TSKE and confium [INFERRED].
  - Kate et al. (eprint 2026/813) obtain aggregation only with Pedersen commitments: "does not achieve full-fledged post-quantum security" [READ abstract].
  - Their post-quantum PVSS "communicates 4.4MB" for 1024 receivers per dealing [READ abstract]. As a publicly verifiable dealing layer for this MPC's random sharings, that is far above the roughly 1 MB per key total.
- **Lattice Bingo (eprint 2026/2432).**
  - Packed asynchronous VSS that "shares Θ(k) secrets among k ≥ (3 + ε)f parties … O(k² poly(λ)) words", with one-shot adaptive secrecy [READ abstract].
  - It has the same corruption gap as (G), and it replaces only the dealing step, not the multiplications.
  - It is the natural dealing primitive if generation must run asynchronously. Its poly(λ) constants are unknown to me.
- **MPC from a shared seed** (§3.3): seed-format conformance and 64-byte releases, at about 42 times the nonlinear work in Boolean MPC.

## 7. The cold reviewer's question

> "With packing, how many colluding validators can decrypt a slot early, and is that more or less than the number needed to break the chain's safety?"

At n = 3f + 1, breaking safety takes f + 1 Byzantine validators (34 of 100; 667 of 2000) [INFERRED from quorum intersection].

- **With the recommended privacy-first packing (P) or packed storage (U):**
  - No coalition of f or fewer learns anything about an unreleased key.
  - The first partial leakage needs f + 1, *the same number that breaks safety*: (c − f)/ℓ of the key's linear information.
  - Full recovery needs f + ℓ: 45 of 100 at ℓ = 12; 889 of 2000 at ℓ = 223.
  - So early decryption is never possible with fewer than it takes to break safety. Full decryption needs ℓ − 1 more. The price in (P) is that generation is guaranteed only against f + 2 − 2ℓ faulty validators (11 of 100; 223 of 2000), with an unpacked fallback.
- **If packing is instead paid from privacy (L):**
  - Partial leakage begins at f + 2 − ℓ (23 of 100 at ℓ = 12).
  - The hint estimate puts practical decryption at about 30–31 of 100, which is **fewer** than the 34 that break safety.
- **In the corruption-gap form (G):**
  - Everything holds at f′ = ⌊(n − 2ℓ + 1)/3⌋ (25 of 100; 518 of 2000).
  - That is fewer than the chain tolerates, so the scheme adds trust beyond the chain's.

## 8. What I did not read

- **Read only in part:**
  - Bootland et al. 2025/699: §§1–2.3, 7.1.5, 9.6.14 of a 15,000-line document. I did not read its MPC protocols, dispute control or proofs.
  - 2026/3231: intro, §§1.1–1.3 and a garbled Table 1.
  - TurboPack 2022/1316: §§1–2.1 only; not its active-security section.
  - DIK10 (2010/106), GPS21 (2021/834), GPS22 (2022/831): abstracts and introductions only.
  - 2026/2220: not Appendix B (proofs).
  - 2019/910 and 2022/058: abstract, introduction and the CBD/B2A paragraphs only. The brief asked for these in full.
  - Lattice Bingo, 2026/813, 2025/1946, 2025/2057, 2026/1854, 2026/3042: abstracts only.
  - The MDPI paper: HTML text of §§1–3.4 and §5; not its proofs or tables.
- **Not read at all** (known only through the summaries cited above):
  - Beerliová-Trubíniová–Hirt (HIM, TCC 2008); Damgård–Nielsen (CRYPTO 2007); Hirt et al. player elimination; BH06 dispute control; CGH+18; GSZ20; BBCG+19; DKL+13 (origin of the square-root trick); Franklin–Yung 1992; SuperPack 2023/307 (extracted, not read); 2026/1100; Guruswami–Sudan; Dachman-Soled–Ducas–Gong–Rossi (LWE with hints); NIST SP 800-227 (referenced by FIPS 203 for key checks).
- **Code:** I read only the confium docs.rs pages and issue bodies, not its source, and only the lib-q README of 0.0.11.
- **Not checked:**
  - adaptive security of the HIM/king/verification stack;
  - any asynchronous variant;
  - validators with unequal stake. Weighted shares mean virtual parties, which interacts with C4, n + ℓ ≤ 3328.

## 9. Open items for the paper

1. Pick a concrete actively secure, identifiable-abort honest-majority MPC with a proof for packed degree D at t = f. Recost against its real constants; my 2× factor and 1.5n HIM constant are estimates.
2. Prove that the random-combination plus Guruswami–Sudan plus KeyValid release decoder works against adaptively chosen wrong shares.
3. Replace `leak.py`'s one-dimension-per-hint model with the LWE-with-hints estimator, if (L) is ever considered.
4. Write the resharing protocol for packed sharings with verification, and cost it.
5. Make the dispute/elimination bound for (P) precise, including degree adaptation after eliminations.
