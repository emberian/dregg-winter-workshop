# L17: remedies for the three negative results

L17 lane, 21 December 2026. Research only. Nothing here is implemented or proved.

**Tags.**
- [READ paper §/Table/Thm] means I or a reading sub-lane read that part of the paper. Abstracts never count.
- [RAN] means a script was run. The scripts and their outputs are in `scripts/`.
- [INFERRED] means my own reasoning or arithmetic.

**Three reading sub-lanes** read the silent-threshold, distributed-broadcast and batched-threshold papers. Their notes carry the per-paper detail and section numbers:
- `notes-ste.md`
- `notes-dbe.md`
- `notes-bte.md`

I read the multi-recipient papers myself. Where a claim below rests on a sub-lane's reading, I say so.

**Yardstick.** Construction A as shipped:
- One FIPS 203 ML-KEM-768 wrap per member: 166 + 1,120·n bytes. That is 112,166 B at n = 100 and 2,240,166 B at n = 2,000, with t = 2n/3. The pqtr-a table prints 112,198 B for n = 100; the 32 B difference changes nothing below.
- Release is a 64-byte seed per (member, slot), published once and independent of any ciphertext.
- The adversary holds up to t−1 slot keys. Some are corrupted members, whose keys may be rogue. Others are honest seeds released below threshold, possibly after encryption.

## 0. Answer to the cold question

*"For each of our three negative results, is there now a post-quantum scheme with concrete numbers that removes it in our threat model, and if not, what exactly is missing?"*

**(1) Shared-randomness compression. Yes for the cryptography, with gaps in the model. Not FIPS 203.**
- **The scheme.** mmCipher (eprint 2025/1000) is post-quantum and reduces to standard MLWE through Matrix Hint-MLWE [READ 2025/1000 §5.1, Thm 5.2].
- **Concrete sizes.** The ciphertext is 1,280 B once plus 32 B per recipient (KEM) or 64 B (PKE) at 128-bit security for N = 1,024 [READ Table 7].
- **It defeats both of our attacks:**
  - *Rogue keys* by a key-well-formedness proof (the KOSK compiler; LNP22 proofs of about 26 KB per key) [READ Remark 4.5, App. C, Table 4].
  - *Released honest keys* by Gaussian flooding of each recipient's component. The width is sized for N hints at q ≈ 2^25 [READ §5.1, Table 3].
- **What I re-ran** [RAN]. I re-ran our least-squares attack against mmCipher's flooding: at 2,000 opened members the error is 256 against a secret of standard deviation 6.3.
  - I also ran the rogue-key attack against the same flooding *without* the proof: 128 rogue keys recover the shared randomness.
  - So both halves of mmCipher's fix are needed.
- **Our sizes would be** [INFERRED]: 7,846 B at n = 100 (14× smaller) and 129,446 B at n = 2,000 (17× smaller).
- **What is missing:**
  - Parameters for N = 2,000.
  - Security when honest keys are released *after* encryption. The paper proves only static corruption; its adaptive compiler doubles the per-member cost.
  - A cheap well-formedness proof for thousands of per-slot keys.
  - A deterministic discrete-Gaussian sampler for our byte-equality agreement check.
  - FIPS 203 compatibility. This one is impossible: q = 3329 cannot hold the flooding. With the largest noise q = 3329 allows, 1,333 opened members still recover 754 of 768 coefficients [RAN].
- **The alternative that needs no proof** is 2025/1655, which rests on the new Oracle-MLWE assumption. Its first parameters were broken in under a minute by 2026/177 [READ 2025/1655 App. A]. I do not recommend it.

**(2) Non-inclusion privacy. No post-quantum scheme in the literature fits our model at a usable cost. A cheap in-model design does exist.**
- **Tree-BTE** (2026/2463) is the best concrete post-quantum batched threshold encryption.
  - Cost: 887.5 KB per ciphertext (2.32 MB for the bound CCA needs), and one 9.7 KB, 21.7 ms partial decryption per server per batch [READ Tables 3–4, via notes-bte].
  - Fit: its release depends on the included ciphertexts, and it relies on one long-lived DKG key.
- **2026/2919** (adaptively secure batched IBE from LWE) has exactly our release shape: a share is a function of (digest of included tags, epoch).
  - Cost: 303.89 MB per ciphertext *bit*, or 4.62 GB as a 3-of-5 threshold with a trusted dealer [READ 2026/2919 §9, via notes-bte].
- **What is missing:** post-quantum batched IBE at practical size, with a key that can be erased per slot.
- **What works today** [INFERRED design, §2.3]: *ticketed lanes*.
  - Per-(member, slot, ticket) ML-KEM keys come from a GGM tree, and tickets are reserved before the block.
  - The release covers exactly the included tickets. It is still independent of any ciphertext, and it is FIPS 203 as before.

**(3) Ciphertext linear in n. No post-quantum scheme removes it in our regime.** Our regime is t ≈ 2n/3, rogue keys, and honest keys released after encryption.
- **Lattice silent-threshold and distributed-policy schemes** fail on four counts:
  - they are static (no corruption after the challenge);
  - they rest on decomposed or succinct LWE;
  - they have no concrete parameters;
  - they become worse than linear, or astronomically large, at min(t, n−t) ≈ n/3 [READ 2026/1716 Def 4.6, Remark 3.8; 2026/3379 Def 7, Cor 4; 2026/1609 Thm 6.2, Cor 6.8; via notes-ste and notes-dbe].
- **HSW25** (2025/1384) is the one usable sublinear scheme. It is post-quantum from ML-KEM alone, accepts rogue keys, and covers one round of corruption after encryption.
  - It gains only with a soft threshold. With privacy against t−1 keys, it opens only once 0.8n–0.9n members release.
  - Then it is 0.23–0.68× our size at n = 2,000 [READ 2025/1384 Def 17, Thm 2, §4; exact-tail arithmetic RAN by the STE sub-lane]. With our exact threshold it saves nothing.
- **What is missing:**
  - a scaled secret sharing with small reconstruction coefficients (called open in 2026/1609 Remark 6.5, via notes-dbe);
  - adaptive security beyond 1-of-n;
  - any concrete instantiation.
- **Inside our own design** the compact answer is still construction B. Its ciphertext is 1,088 B plus AEAD, but its privacy threshold is f, and every key needs an MPC [READ L13 §1.2 table, citing L9].

## 1. Negative result 1: shared-randomness compression

### 1.1 What the literature now has

**mmCipher, eprint 2025/1000 (Wang, Steinfeld, Saarinen, Esgin, Yiu; USENIX Security 2026).** I read the abstract, §1–2, §3.3, §4, §5.1–5.3, Table 3, Tables 7–9, App. C and the App. E remarks.
- **Construction.** One public matrix A. The sender's shared randomness (r, e_u) is drawn from D_σ0, giving ct0 = A r + e_u. Recipient i gets c_i = ⟨b_i, r⟩ + y_i + ⌊q/2⌋·m_i with fresh y_i drawn from D_σ1, compressed to d_v = 2 bits [READ Fig 6, §5.3].
- **What a corrupted recipient learns.** Its "hint" is the decryption error h_i = ⟨r, e_i⟩ − ⟨e_u, s_i⟩ + y_i [READ Fig 6 HintGen]. That is exactly the integer equation our attack 2 solved. The difference is that y_i is a wide Gaussian.
- **Security notion.**
  - mmIND-CPA^KOSK: the adversary chooses ℓ honest keys and N−ℓ keys of its own, and *must hand over their secret keys* [READ §3.3, Fig 2].
  - The KOSK compiler removes that requirement. It attaches to each public key a multi-proof-extractable NIZK that the key is well formed [READ Remark 4.5, App. C, Construction C.1].
  - Adaptive corruption (mmIND-ATK^Cor, a corruption oracle that reveals sk_i) is reached by a double-encryption compiler: N becomes 2N recipients with one ct0 [READ App. A.3, Remark E.4].
- **Assumption.** Matrix Hint-MLWE reduces to MLWE_{m+N} if the sampleability condition holds.
  - The hint-matrix norm bound grows with the number of hints, B := N(m+n)(dν)² [READ Thm 5.2, Eq. 8, §5.3].
  - The parameters are therefore fixed for a stated N (mmSetup(1^λ, N); N = 2^10 in Table 3).
- **Parameters, 128-bit.** N = 2^10, ⌈log q⌉ = 25 (q = 2^25 − 2^12 + 1), d = 256, m = n = 4, ternary keys, σ0 = 15.9, σ1 = 368,459 [READ Table 3, App. D].
- **Sizes, 128-bit** [READ Table 7]:
  - Multi-recipient KEM ciphertext at N = 1,024: 33.25 KB, against 768 KB for ML-KEM.
  - Per-recipient extraction: 1.28 KB (KEM) or 1.31 KB (PKE).
  - Public key: 3.16 KB per recipient.
  - Hence ct0 = 1,280 B, and each recipient adds 32 B (KEM, by reconciliation) or 64 B (PKE) [INFERRED from Table 7 rows].
- **Proof cost.** LNP22 key proofs are 26,473 B, take 0.078 s to prove and 0.040 s to verify [READ Table 4]. The variant that is multi-proof extractable (Katsumata transform) is not implemented [READ App. C.1].
- **Implementation status.** The artifact's Gaussian sampler is "approximate and not constant-time; it is a placeholder" [READ footnote 7].

**Liu–Sotiraki–Tromer–Wang, eprint 2025/1655 (Asiacrypt 2025).** I read §1–2, §4, §5, §6.1–6.4, §7, §10 and App. A.
- **§5 attacks.** It lists the attacks on shared-randomness mmPKE with malicious keys: copy a key, shift a key by an LWE sample, and build a trapdoor from w = O(n log q) keys [READ §5]. Our rogue-key attack is an instance of the last; our three keys suffice because our keys are not checked at all.
- **Remedy.** Mask each recipient's component with a uniform u_i and derive the key as H(u_i), plus a check tag G(u_i) [READ §6.2, Alg. 2–3].
- **Security.** IND-CPA against malicious keys, with no proofs, under a new assumption, Oracle MLWE [READ Thm 6.2, Thm 6.3]. OMLWE is:
  - broken for small or fully splitting rings at polynomial q [READ §7.1];
  - provably equal to MLWE only when p = q [READ Lemma 7.2];
  - a conjecture for the regime actually used: non-splitting ring, p ≪ q [READ §7.3].
- **Broken parameters.** The first parameters were broken in under a minute by the neighbourhood-search attack of 2026/177 [READ App. A].
- **Revised sizes** [READ App. A]: about 300 KB per 1,000 recipients at N = 128, 160 KB at N = 64, or 45 KB at N = 8 with σ = 2^16 and modulus switching.
- **The authors' own view.** "for practical deployment … the solution in [mmCipher] may be preferred" [READ App. A, "Concurrent work"].
- **Ring.** The scheme needs a ring that does not split. ML-KEM's NTT-friendly ring is the case §7.1 breaks [INFERRED].

**Not fixes for us:**
- **2022/1046** (Alwen et al.) is a single-message mKEM with an adaptive-corruption compiler. Its mmPKE batches only *consecutive identical* messages, so with distinct shares it costs the same as the trivial scheme [READ abstract, §2–3; 2025/1000 §1 and Fig 1 describe the same limitation].
- **2025/1583** is single-message mPKE (Kyber1024 packing, 1,280 + 128·L bytes) with all keys generated by the challenger [READ §6.1–6.2, Table 10, Def 25].

### 1.2 Does the fix defeat both of our attacks? [RAN]

Scripts: `scripts/flooding_vs_lsq.py` (output in `flood.out`) and `scripts/rogue_vs_flooding.py` (output in `rogue.out`). I gave the attacker the *exact* integer hint, with no compression error, which is generous to the attacker.

**Attack 2 (released honest keys, least squares):**

| Setting | Opened members | LSQ error std (secret std) | r coefficients exact |
|---|---:|---:|---:|
| ML-KEM-768, CBD noise | 256 | 0.00 (1.0) | 768/768 |
| ML-KEM-768, Gaussian flooding at the q = 3329 maximum (std 133) | 1,024 | 0.26 (1.0) | 731/768 |
| same | 1,333 | 0.22 (1.0) | 754/768 |
| mmCipher-128 (σ1 = 368,459) | 1,024 | 352.7 (6.34) | 2/1024 (chance) |
| same | 1,333 | 308.8 | 2/1024 |
| same | 2,000 | 256.0 | 3/1024 |

- Flooding within q = 3329 does not help. Below threshold, the attack still gets 754 of 768 coefficients, and a small search finishes the job [INFERRED].
- mmCipher's flooding defeats least squares. The error falls as 1/√(opened), so reaching error ≈ 1 would take on the order of 10^8 opened members [INFERRED from the three rows].
- The optimal attack is lattice reduction on MLWE plus hints, not least squares. Theorem 5.2 and mmCipher's estimator choices are what cover it. I did not run a lattice attack.

**Attack 1 (rogue keys) against mmCipher's flooding, with no well-formedness proof:**

| Rogue keys | Coefficient bound | r coefficients exact |
|---:|---:|---:|
| 8 | 20,000 | 200/1024 |
| 32 | 10,000 | 931/1024 |
| 64 | 10,000 | 1011/1024 |
| 128 | 10,000 | 1023/1024 |

- The rogue keys are large, arbitrary b_i. They raise the signal above the flooding and still do not wrap mod q/2.
- 128 rogue keys is far below t−1 = 1,333. Once r is known, every honest c_i opens, because y_i is much smaller than q/4 [INFERRED].
- So flooding without key proofs is broken. Key proofs without flooding are broken too: attack 2 needs only honestly formed keys.
- *Both* are needed, which is exactly mmCipher's design.

**The other fixes ember asked about** [INFERRED]:
- *Per-subset randomness* does not help. A coalition of t−1 has many members in every subset. Subsets small enough to matter lose the compression.
- *Registration checks without zero knowledge* (for example "at least half the coefficients nonzero", which 2025/1655 Alg. 3 line 8 uses) stop t = (c, 0, 0) but not the dense rogue keys above. Those keys can even be made indistinguishable from honest keys [READ 2025/1655 §5].

### 1.3 Fit with our model

- **Static corruption: covered.** The corrupted members plus the honest seeds released below threshold supply at most t−1 hints, which is within N if parameters are set for N ≥ n_max [INFERRED from Thm 5.2].
- **Release after encryption is a proof gap.** Hint *distributions* do not depend on timing. But the static proof turns honest keys into uniform MLWE samples, and those can no longer be opened later. This is the "commitment problem" that 2022/1046 also names [READ 2022/1046 §3, footnote 6].
  - The fix that is on paper is mmCipher's Remark E.4: two keys per member, one secret kept [READ App. E].
  - It costs 1,280 B + 128 B·n, i.e. 14,246 B at n = 100 and 257,446 B at n = 2,000, still 7.9× and 8.7× smaller than today [INFERRED].
  - Today's per-member ML-KEM scheme has the same "late opening" proof gap [READ pqtr-a "What I did not do"], so this is not a regression.
- **Key proofs: in tension with per-slot keys.** One 26 KB proof per (member, slot) key is too heavy for a wide calendar.
  - The cheap option is one hash-based proof per member per calendar. It would show that every key under the committed Merkle root is KeyGen(PRF(seed, slot)) with ternary (s, e), and that the leaf binds Keccak(seed).
  - It is extractable in the ROM, which gives KOSK. I have not sized such a proof [INFERRED].
  - The existing FraudProof does not replace it. It fires only at release, while a rogue key does its damage when the ciphertext is made.
- **Agreement check.** Our "re-encrypt everything from K and compare bytes" needs every Gaussian sample to be a deterministic function of the K-derived coins. That needs an exact, portable, constant-time discrete Gaussian sampler with σ1 ≈ 368k. mmCipher's artifact does not have one [READ footnote 7].
- **FIPS 203: no.** The modulus, distributions, dimensions and Gaussians all differ, and the encryption algorithm is no longer FIPS 203 per recipient. No FIPS 203-compatible compression exists below 1,088 B per member [INFERRED from §1.2 table row 2].

### 1.4 Short spec: compact-wrap mode (research build, opt-in per policy leaf)

All of this is [INFERRED].
1. **Parameters.** mmCipher-128 structure with N_max = 2,048. Re-derive σ0, σ1 and q from Thm 5.2 with B = N_max(m+n)(dν)², and run the lattice estimator. Expect q around 2^25–2^26 and σ1 about √2 × 368k.
2. **Keys.** Per (member, slot): (s, e) are ternary, from SHAKE(seed ‖ "mm" ‖ slot); pk = Aᵀs + e, with A expanded from a global seed. The leaf commits Keccak(seed) and Keccak(pk), as today. Each member's calendar carries one well-formedness proof Π_cal. The registry verifies it once, and senders accept only keys under a verified root.
3. **Encryption.**
   - Derive (r, e_u) from X("mm-r0" ‖ K ‖ h). Then ct0 = compress_du(A r + e_u).
   - For member l: y_l = DGauss_σ1(X("mm-y" ‖ K ‖ h ‖ l)), and c_l = compress_2(⟨b_l, r⟩ + y_l + ⌊q/2⌋·share_l), with the 256-bit share as the PKE message. That is 64 B per member.
   - Formula gates and the AEAD body are unchanged.
4. **Opening.** Admit releases as today: the seed must regenerate pk. Decrypt the admitted c_l, interpolate K, re-derive all of ct0 and every c_l, and require byte equality.
5. **Adaptive variant.** Two keys per (member, slot). The release reveals the kept one, and the wrap goes to both (Remark E.4).
6. **Size.** 166 + 1,280 + 64·n bytes, or 128·n bytes per member in the adaptive variant.
7. **Gate before any code.** A statement of the static G-EPE game for this mode, written against Thm 5.2 and Construction C.1, plus a parameter run for N_max = 2,048.

## 2. Negative result 2: non-inclusion privacy

### 2.1 Literature (read by the BTE sub-lane; details and section tags in notes-bte.md)

- **Tree-BTE, 2026/2463 (RLWE).**
  - Cost:
    - 887.5 KB per ciphertext with honestly sampled noise, or 2.32 MB under the deterministic bound that CCA needs;
    - a 9.7 KB, 21.7 ms partial decryption per server per batch of 1,024;
    - 20.4 s of public tree decryption per batch.
  - The numbers are estimates and the implementation is partial [READ Tables 3–5, abstract].
  - Correction to my brief: the 20 s is public work, not each server's release [READ §2.2].
  - Fit with our model:
    - the server decrypts an aggregate of the included ciphertexts, so the release depends on the ciphertexts;
    - the key is one long-lived Willow DKG key;
    - corruption is static;
    - a single collusion of t servers opens every non-included ciphertext ever sent [READ §2.2 Step 0, §2.3; INFERRED].
- **Batched IBE from lattices.**
  - 2026/2919 has our shape exactly: a share is a function of a public SIS-Merkle digest of the included identities and the epoch. It is one round, adaptive and plain-model LWE. But:
    - non-threshold: 303.89 MB per ciphertext bit and a 79 MB batch key;
    - threshold 3-of-5: 4.62 GB, with a trusted dealer and TFHE;
    - at most one batch key per epoch [READ §1, §8, §9 Tables 2–3].
  - BLT25 (2025/1254) is LWE + ROM, with a dealer, asymptotic only. 2026/2919 estimates "hundreds of terabytes" for one of its sampler matrices [READ 2025/1254 §1, §6; 2026/2919 §9].
- **Not post-quantum, or not usable:**
  - 2026/2087, 2026/2205, 2026/754 (BTX) and 2026/1452 are pairing-based.
  - 2026/2822 uses a trusted authority and partial decryption per ciphertext.
  - 2026/2697 needs compute-and-compare obfuscation (abstract only; listed in WANTED.md).
  - 2025/2048 is "release-on-event 2-of-2 with a BTE half". Its non-inclusion privacy comes entirely from the BTE half.

### 2.2 What the literature is missing, stated precisely [INFERRED]

**Non-inclusion privacy forces the release to depend on the included set.**
- Our release must be independent of ciphertexts. The only way to have both is to make the *event* "these tags were included", and to give authorities a key derivation over that exponentially large event space.
- That is batched IBE. The lattice versions pay for the exponential space with a long-lived master key and heavy machinery. The sub-lane's reading of 2026/1452 gives a reason: batched IBE amounts to a multi-message signature plus extractable witness encryption [READ abstract, via notes-bte].

**Missing:**
- a post-quantum batched IBE or BTE with ciphertexts in the tens of KB;
- a key that can be erased per slot, giving forward branch secrecy;
- no trusted dealer;
- security against corruption after the challenge.

### 2.3 Remedy that fits today: ticketed lanes

Design by the BTE sub-lane [INFERRED; arithmetic RAN in its scratchpad]. I checked it against our model.

**Mechanism.**
- **Keys.** Operator i's slot seed is the root of a depth-log₂M GGM tree. Leaf j is the keygen seed of ML-KEM key ek_{i,s,j}. The calendar leaf for slot s commits a Merkle root over Keccak(ek_{i,s,j}) for j < M.
- **Admission.** In block s−1 the sender reserves ticket j for slot s. The reservation binds j to the sender's signing key, and only ciphertexts signed by that key count for ticket j. The sender seals exactly as in construction A, to (ek_{i,s,j}) for all i.
- **Event.** The event is "ticket j of slot s is in the finalized block". Operators read only the block's ticket list (about 2 KB at 1,024 tickets) and never a ciphertext.
- **Release.** Each operator releases the minimal GGM cover of the included set. Each node carries a path to the committed root.

**Costs at n = 100, M = 4,096, 1,024 included.**
- **Ciphertext:** 112,166 B + 2 B, unchanged.
- **Release per operator:**
  - random inclusion: about 892 nodes (28.5 KB) plus about 49 KB of multiproof;
  - tickets issued in order and included as a contiguous prefix: one node plus a 2-hash proof;
  - prefix with 1, 8 or 32 holes: about 11, 50 or 137 nodes.
- **Operator key generation:** M ML-KEM keygens per slot, about 0.1 s at an assumed 25 µs each (not measured).
- **Senders** fetch n encapsulation keys with paths.

**Properties.**
- **What it fixes.**
  - Non-inclusion privacy holds, and the release stays independent of ciphertexts.
  - Forward branch secrecy improves. After the slot an operator punctures, i.e. erases unreleased ticket subtrees, so a later corruption of t operators does not open past excluded ciphertexts. BTE cannot do this, because its key is long-lived.
  - Encryption stays FIPS 203.
- **What it costs.**
  - A reservation step and a bounded ticket space M per slot.
  - A proposer who assigns one ticket twice. The signature binding stops copies; double assignment must be slashable.
  - A sender who reuses a ticket links its own two ciphertexts.
- **What it does not fix.** It does nothing for rogue keys or for result 3.
- **Interaction with §1.4.** Compact wraps need a well-formedness proof per key. Ticketed lanes multiply keys by M. Together they need a per-calendar batched proof. That is affordable only if one hash-based proof can cover about n·M·slots keygens, which I have not sized.

**Short spec (delta to pqtr-sched).**
1. **Commitment.** Add a ticket space: `Commitment.ticket_bits` (12 by default). The slot leaf commits a Merkle root over Keccak(ek_{s,j}).
2. **New wire types.**
   - `TicketRelease { slot, cover: Vec<(depth, index, node_seed)>, proofs }`.
   - `Release` becomes the special case cover = {root}, i.e. release all.
3. **Admission.** A ticket j counts as included iff the finalized block lists (s, j, sender_pk), and the ciphertext is signed by sender_pk and names j in its header.
4. **Opening.** An opener derives leaf seeds from the cover nodes and admits a member's release for ticket j only if the regenerated ek_{s,j} hashes to the committed leaf.
5. **New evidence.** Two cover nodes from one operator for one slot whose ticket sets differ from the finalized list. This is checkable with Keccak alone, like `Equivocation`.
6. **Erasure.** After finality an operator erases every GGM node that is not an ancestor of a released node.

## 3. Negative result 3: ciphertext linear in n

### 3.1 Literature (read by the STE and DBE sub-lanes; detail in notes-ste.md and notes-dbe.md)

- **Lattice STE: CWY 2026/1716 and LiSTEn 2026/3379.**
  - Both are static, with no corruption queries [READ CWY Def 4.6; LiSTEn Def 7].
  - Both rest on decomposed or succinct LWE.
  - Both fix N_max or τ_max at setup.
  - Neither gives concrete parameters.
  - Sizes:
    - CWY's ciphertext is Õ(t) per *bit*, and its Remark 3.8 says growth with the number of corrupted keys is inherent on that route;
    - LiSTEn grows as τ^{11+θ} (decomposed LWE) or τ^{3+θ} (succinct LWE), with τ = min(t, N−t+1) ≈ n/3 for us [READ Cor 4].
  - The sub-lane's magnitude guesses, with constants set to 1, are 0.37–13 MB per bit (CWY) and tens of MB to about 150 GB per bit (LiSTEn) [INFERRED, notes-ste].
- **Distributed monotone-policy and broadcast schemes: 2026/1609, 1547, 1464, 792, 1417, 3383.**
  - Broadcast encryption is a 1-of-n policy.
  - The threshold schemes are sublinear only for t = o(N^{1/12}) or N−t = o(N^{1/6}). Their modulus must absorb coefficients of size N^{min(t²/2, N−t)}, which means log q ≥ 219 bits at n = 100 and ≥ 7,300 bits at n = 2,000 [READ 1609 Thm 6.2, Cor 6.8; arithmetic RAN by the DBE sub-lane].
  - None allows an honest key to be corrupted after the challenge. 1609 says adaptive security beyond 1-of-N is open [READ 1609 §1.1, Def 4.2].
- **HSW25, 2025/1384.**
  - Construction: the trivial scheme run on a random hidden committee of m members, using an anonymous KEM.
  - Assumptions: ROM plus Kyber anonymity. The isogeny NIKE is optional.
  - Threat model:
    - rogue keys allowed;
    - one round of corruption after the challenge;
    - ciphertext Θ(κ/ε²) KEM entries, where ε is the gap between the adversary's keys and the releasers [READ Def 17, Fig 3–4, Thm 2, §4].
  - With privacy against t−1 keys and opening from t, m = n: nothing is saved.
  - With opening from R releasers [exact hypergeometric tail RAN by the STE sub-lane]:
    - n = 2,000, R = 1,600: m = 1,025, 0.55× (κ = 40) or 0.68× (κ = 64);
    - n = 2,000, R = 1,800: 0.23–0.33×.
  - Costs:
    - a 2^−κ chance per ciphertext of failing liveness or privacy;
    - trial decryption of up to R·m entries without the NIKE;
    - one release round only.

### 3.2 What is missing [INFERRED unless tagged]

- A post-quantum scheme proved against corruption after the challenge, not only static corruption, at t ≈ 2n/3.
- A secret sharing with poly(λ, log N) reconstruction coefficients, which 1609 Remark 6.5 leaves open [READ via notes-dbe].
- Any concrete parameter set.
- Plain LWE instead of decomposed or succinct LWE.

On the simulation route, CWY Remark 3.8 suggests the ciphertext must grow with the number of corrupted keys. Our adversary holds up to t−1 ≈ 2n/3 of them, so linear may be forced for exact thresholds. The only escape found is HSW's soft threshold.

### 3.3 Remedies inside our design

1. **Shrink the constant.** Compact-wrap mode (§1.4): 64 B instead of 1,120 B per member. That is 129 KB at n = 2,000, still linear.
2. **Use B for the few slots everyone shares.** Construction B gives 1,088 B + AEAD, at the price of privacy threshold f and an MPC per key [READ L13 §1.2, §3 item 1].
3. **Soft threshold by hidden committee (HSW25)** for big rosters where "open once 0.8n have released" is acceptable. It stays ML-KEM throughout.
4. **Committees as atoms** [READ L13 §3 item 6]: the ciphertext is (number of committees) × 1.1 kB, with weaker adaptive security.

## 4. Recommendation: what to change, since everything is flexible

All [INFERRED].
1. **Keep construction A with FIPS 203 wraps as the default leaf.** Nothing found beats it on assurance. Retire the shared-randomness idea in its pqtr-a form for good: our flooding run shows q = 3329 cannot carry it.
2. **Build ticketed lanes next** (§2.3).
   - It is the only non-inclusion remedy that is post-quantum, concrete, ciphertext-independent and FIPS 203 today.
   - It also gives per-slot forward secrecy for excluded orders, which no BTE has.
   - Make inclusion in-order by default, so releases stay at O(log M) nodes.
3. **Open compact wraps as a research build with gates.** Gates come first:
   - parameters for N_max = 2,048;
   - the static G-EPE statement for compact wraps;
   - a sized batched well-formedness proof;
   - an exact discrete Gaussian sampler.

   Build only if all four pass. Offer it per policy leaf, so FIPS-only deployments are untouched.
4. **For result 3, stop looking in the silent-threshold literature for exact thresholds at 2n/3.** Use B for shared slots. Offer HSW-style hidden committees only as an explicit soft-threshold option, with its κ and R in the policy.
5. **Paper framing.**
   - State that non-inclusion privacy and ciphertext-independent release can coexist only when the event names the included set.
   - Ticketed lanes realise this with an enumerated set and a bounded M.
   - Batched IBE realises it with an exponential set, at GB cost after the quantum transition.

## 5. Open problems

1. A post-quantum batched IBE with KB-scale ciphertexts and a per-epoch erasable master key.
2. A Matrix Hint-MLWE proof for corruption *after* the challenge without double keys, for example using the K-derived-coin random-oracle structure of our wraps.
3. A hash-based proof that a whole committed calendar of lattice keys is well formed and short, with its size and prover time.
4. Parameters for mmCipher-style compact wraps at N = 2,048 and 4,096, and the lattice-estimator cost of hint attacks with t−1 = 1,333 hints.
5. Ticketed lanes under censorship: the release-size distribution when a proposer leaves holes on purpose, and whether in-order issuance leaks timing.
6. HSW25 with many ciphertexts per slot (a union bound over κ), and with multi-round release (their Remark 3 conjecture).
7. Whether compact wraps and ticketed lanes can share one well-formedness proof per calendar.

## 6. What I did not read

- **2025/1000 (mmCipher):**
  - the proofs in App. F;
  - the reconciliation KEM construction (App. B), whose sizes I took from Table 7;
  - Construction E.1 in full;
  - the Lether follow-up 2026/076 (catalog abstract only).
- **2025/1655:** §8 beyond the start, §9, App. B (old parameters), and the proofs. **2026/177** (the neighbourhood-search attack): catalog abstract only; its content as summarised in 2025/1655 App. A.
- **2022/1046:** §4 onward (FO transform, implementation).
- **2025/1583:** everything except the abstract, §6.1 and Table 10.
- **Not checked:** I did not verify mmCipher's estimator numbers. I ran no lattice attack, only least squares.
- **Reading sub-lanes:** see "what I did not read" at the end of notes-ste.md, notes-dbe.md and notes-bte.md. Highlights:
  - CWY and LiSTEn proofs;
  - 1609/1547/1464 hybrids;
  - 2026/2919 §5–7;
  - Willow beyond §2, §4 and §5.2;
  - 2025/1254 internals.
- **Unavailable:**
  - 2026/2697: abstract only. The eprint PDFs are Cloudflare-gated; it is listed in WANTED.md.
  - 2025/1600: withdrawn.
- **Not opened:** 2026/1352 (dead man's switch), 2026/1141 (DASTE), 2026/1428 (consistent broadcast encryption). These were found by a catalog search (`scripts/catsearch.py`) and seen only as catalog abstracts.
- **Web:** none. Everything came from the mirror, ember's Desktop copies of 2026/3379 and 2026/3383, and the mirror's metadata catalog.

## Files

- This report: `<scratch>`
- Sub-lane notes:
  - `<scratch>`
  - `<scratch>`
  - `<scratch>`
- Experiments:
  - `<scratch>` and `flood.out`
  - `<scratch>` and `rogue.out`
- Paper text: `<scratch>`
- Sub-lane scripts, in another scratchpad:
  - `<scratch>`
  - `<scratch>`
  - `<scratch>`
