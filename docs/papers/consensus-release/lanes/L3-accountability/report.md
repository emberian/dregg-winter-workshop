# L3: Is "collusion is unstable because colluders must exchange self-incriminating shares" known, and is it sound?

20 December 2026. The question concerns the Accountability bullet of `~/dev/dregg-winter-workshop/docs/papers/consensus-release/OUTLINE.md` and the sentence under Novelty that says the paper gets stronger "if the accountability argument … is formalized".

## Verdict

The idea is known and already formalized. Dziembowski–Faust–Lizurej–Mielniczuk (CCS 2024) call it "secret sharing with snitching". Chiang et al. (eprint 2024/794) give the threshold-decryption version, "self-incriminating proofs". Kelkar–Ganesh–Partap–Bonneau–Weinberg (CCS 2025, eprint 2025/1582) give the game theory. Their result is that no whistleblowing mechanism resists colluders who post a large enough retaliation deposit. All three papers open by naming the MPC attack, which the root suspected.

As written, the claim fails for Construction A, and the colluders do not even need MPC. Each colluding validator decapsulates its own wrapped Shamir share for each ciphertext and passes on that share, never its 64-byte seed. A per-ciphertext share cannot serve as evidence:
- nobody can verify it publicly;
- the sender also knows it;
- anyone holding the plaintext key K can fabricate t−1 such shares.

A weaker version can be made true. It needs four additions:
- an MPC-hard and TEE-hard decoding step;
- a judge and an evidence channel that the colluding quorum cannot censor;
- deposits sized to a bounded per-slot value;
- the assumption that no single mutually trusting coalition holds a quorum.

Its main cost is that honest release becomes slow. The work grows with how long ciphertexts sit unopened, so the repair suits short windows (one batch) and is impractical for ciphertexts armed months ahead.

## 1. The strongest attack, step by step

### Attack 1: exchange per-ciphertext shares, not seeds (Construction A as written; no MPC needed)

Setup, as in the outline: validator j can derive `seed_{j,s} = PRF(master_j, s)` for any future slot s. A ciphertext to slot s is `(AEAD_K(m), {ct_j = Encaps(pk_{j,s}) ; w_j = Wrap(ss_j, k_j)}_j)`, where `k_j` is j's Shamir share of K.

1. A sender posts a ciphertext c to slot s. Slot s has not finalized.
2. Each colluder j in a coalition J with |J| ≥ t derives `seed_{j,s}` locally, regenerates `sk_{j,s}`, decapsulates `ct_j` to get `ss_j`, and unwraps `k_j`. This is exactly what j does at an honest release, minus publishing the seed.
3. Each colluder sends `k_j`, or `ss_j`, to a combiner or to all the others. This takes one message per ciphertext, and many ciphertexts can be batched in one message.
4. The combiner interpolates K and opens m before slot s finalizes.
5. A would-be informant now holds `{k_j}` and `{ss_j}` for c. None of this is evidence a judge could accept without becoming framable:
   - (a) `k_j` is not publicly checkable against `pk_{j,s}`. ML-KEM decapsulation has no public verification.
   - (b) `ss_j` can be checked against `w_j` if the wrap is authenticated. But the sender of c generated `ss_j` itself, and anyone can be a sender. A judge that accepted `ss_j` would let any sender frame validator j by encrypting a ciphertext and "reporting" its own randomness.
   - (c) Anyone who knows K can produce t−1 "shares" for any chosen validators that interpolate to K, because a degree-(t−1) polynomial with f(0) = K can pass through any t−1 points.

   So the only unframable evidence Construction A offers is the seed, and the colluders never need to move it.

Boneh–Partap–Rotem state the general form [READ, 2023/1724 §1]: "a quorum of t parties has enough information to derive the secret key share of every other party", and "a more sophisticated set of t parties would jointly generate a 'master' key that lets the adversary decrypt, but cannot be traced to anyone". Kelkar et al. state the matching impossibility [READ, 2025/1582 Remark 2]: servers can hand over intermediate results "with either no proof, or just a designated verifier proof", so the receiver cannot prove the result to the judge. Chiang et al. list, as an open problem, unforgeability against parties "who know its plaintext message and randomness" [READ, 2024/794 §6].

### Attack 2: MPC or TEE reconstruction (the root's suspected hole)

This attack covers the case where the scheme is changed so that only per-slot material can decrypt.

1. The colluders load their per-slot seeds, or their Shamir shares, into one TEE run by the cartel, or secret-share them into an MPC.
2. The enclave or the MPC does the reconstruction and decryption. It outputs only what the cartel needs: the plaintext to a designated party, or just a decision bit such as "buy" or "front-run tx #17".
3. No colluder ever holds another colluder's share, so nobody has a snitching proof. Dziembowski et al. name this the "MPC attack" and show that it defeats every share-based proof [READ, 2024/1610 §1, "A straw-man idea"].

### Attack 3: run a decryption service, not a decoder

Traitor tracing for threshold decryption (Boneh–Partap–Rotem) traces a stateless decoder given black-box access. Its authors note that a quorum can instead run "an anonymous decryption service" that keeps state, refuses malformed or tracing ciphertexts, and "panic[s] and shut[s] down" [READ, 2023/1724 §1.1].

They argue that an outside briber dislikes this, because the service learns the plaintext first. In consensus release, though, the colluders are the beneficiaries, so the service form is the natural one. Construction A has a further weakness here: a cartel holding more than t shares can spot a tracing ciphertext (a share off the polynomial) by checking consistency, and can decode around it. [INFERRED]

### Attack 4: smart collusion (retaliation contracts) and compensation

Suppose snitching proofs do exist, for example under an individual-cryptography scheme. The cartel can still:
- lock large deposits in a contract that burns all of them if any whistle is blown. Kelkar et al. prove that any mechanism collecting a whistleblowing deposit of at most V + γ (V being the per-player gain from colluding) is broken by a retaliation deposit of at most (n−1)·γ, or (t−1)·γ for (t, n)-collusion (Theorem 7.2, §8.1), and that "unconditional security is impossible against smart colluders even when whistleblowing is anonymous and can identify all colluding players" [READ, 2025/1582 §1.1, §7.2, §8.1];
- buy insurance from an arbiter that pays back whoever gets punished. Bormet et al. close this one with self-punishment that cannot be told apart from real punishment, so the arbiter cannot tell a real loss from a staged claim [READ, 2025/1119 §1, §1.1].

### Attack 5: the colluders are the judge

This attack is specific to this paper and is not in the literature I read. With release threshold equal to the consensus quorum, the cartel is a finalizing quorum of the chain that hosts the slashing logic.

1. The cartel decrypts early and then finalizes X as planned.
2. Evidence of early release, such as a seed shown before finality, is valid only before slot s finalizes. After that the seed is public by design, and "it was shown early" can no longer be proven unless it was timestamped elsewhere.
3. The cartel controls inclusion until finality, so it censors the evidence transaction until the evidence expires.

Evidence for an outcome that never finalizes (a seed for (t, X')) stays valid indefinitely, but the cartel can censor that as well, for as long as it holds the quorum. Kelkar et al. make the general point that accountable cryptography "often assumes trusted executors" and fails when "this executor is rational and could collude" [READ, 2025/1582 §1.1]. Wu needs "timely inclusion … while its signers remain eligible" [READ, 2026/2273 §1, abstract].

There is one more route [INFERRED]. For predicates the cartel can steer without equivocating, such as "heartbeat missed", it can make X finalize legitimately by censoring the heartbeat, which produces no cryptographic evidence at all.

### Attack 6: one trusted leader

All colluders send their shares to one leader, who is also the main beneficiary. Only the leader can snitch. DFLM24 use this exact strategy to show that the snitcher must be chosen adaptively [READ, 2024/1610 §2.4.5]. Against the outline's naive scheme, the collusion is unstable only if the leader defects. A large staking operator that controls a quorum by itself is the degenerate case. Every snitching definition excludes it: coalitions of parties who trust each other must each stay below t [READ, 2024/1610 §2.1.2].

## 2. The repaired claim

> **Claim (repaired).** Suppose the following hold:
> - (i) Reconstructing any information about a slot's plaintext requires an MPC-hard and TEE-hard decoding step, whose inputs let some participant snitch (secret sharing with snitching, or a self-incriminating threshold decryption layer).
> - (ii) Evidence is admissible on a judge that the colluding quorum cannot censor or outvote, or it carries a timestamp from outside the cartel's control.
> - (iii) Each validator posts a whistleblowing deposit D ≥ V + γ, where V bounds the per-validator gain from early decryption of the slot, and the mechanism is the 1-whistle mechanism of Kelkar et al.
> - (iv) No set of mutually trusting validators reaches the threshold.
>
> Then no coalition with retaliation deposits of at most (t−1)·γ per member has a subgame-perfect equilibrium in which it decrypts early.
>
> This is "deterred up to a retaliation budget", not "unstable". Against unbounded retaliation, nothing works.

The mechanism, with what each piece costs:

| Piece | Source | Assumption | Post-quantum? | Cost |
|---|---|---|---|---|
| MPC-hardness from hashing: decoding needs about 2^d partial-preimage searches per instance, and the inputs are the snitch proof | DFLM24 (2024/1610), Strong SSS (2025/1119), TSIPE in 2024/794 | Hashing inside MPC is slow (multi-party random oracle with a "slow query" budget σ). Proofs are in the ROM. | Plausibly yes. Quantum computing does not speed up MPC, and Grover needs the input in the clear. No QROM proof is given in what I read. [INFERRED] | Honest reconstruction takes Θ(t·σ) hashes on mining ASICs [READ, 2024/1610 §4.3.1]. In DFLM24 and Strong SSS, sharing is an interactive MPC between dealer and shareholders [READ, 2024/1610 Fig. 3; 2025/1119 §1.2]. That breaks "senders encrypt offline". In TSIPE the encrypter does the proof of work itself, at about the cost of honest decryption [READ, 2024/794 §5.2]. |
| TEE-hardness | DFL23 §1 [READ]; Complete Knowledge (2023/044) §I, App. C [READ] | No TEE reaches ASIC hash rates. Kelkar et al. quote an ASIC at about 2^47 H/s and SGX at about 2^26 H/s, against a 10,000-CPU adversary. | Not a cryptographic assumption, so post-quantum status does not apply. | Assumes ASIC-class hardware for whoever decodes honestly. |
| Sequential variant (iterated squaring) | 2026/2418 | A new knowledge assumption: computing 2^(2^T) mod N jointly forces someone to learn a multiple of N. Also the order or factoring assumption. | No. Shor finds N as the order of the public g in Z_R*, which defeats snitching, and defeats secrecy too unless an information-theoretic share is added (their §3.4). | It is also not TEE-hard [INFERRED]. An enclave does T squarings at about CPU speed, so a cartel enclave reconstructs with no slowdown. The paper does not discuss TEEs. Each ciphertext needs two structured RSA moduli. |
| Arbiter or insurance resistance | Strong SSS (2025/1119) | Self-punishment indistinguishable from real punishment, using NIZKs | Only with post-quantum NIZKs (hash- or lattice-based); the paper does not fix one. | NIZK per share |
| Deposit sizing against retaliation | 2025/1582 §7.1, §8.1, §9 | V must be bounded. Their §9.3 says V for threshold decryption "could be arbitrarily large" except in specific deployments such as encrypted mempools. Their fix is insurance: the sender declares W and pays a premium. | Not cryptographic. | Locked stake of order V + γ per validator per concurrently armed slot |
| Judge outside the cartel | Not in the literature I read; specific to this paper [INFERRED] | An external ledger or timestamp, or social slashing by fork | Its signatures must be post-quantum. | An extra trust anchor. This contradicts "no trust added beyond the chain's". |

**The cost grows with the exposure window** [INFERRED, from DFLM24 §4.3.1 and PoCK's adversary numbers]. The slow-query budget σ has to cover everything the cartel can do in MPC or TEEs from the moment a ciphertext is posted until legal release. Illustration, with constants dropped:
- Assumptions: an adversary with 10,000 SGX machines at 2^26 H/s (2^39.3 H/s in total), t = 67, and honest decoding on one 2^47 H/s ASIC.
- 12-second window: σ ≈ 2^43. Honest work is about 2^49 hashes, about 4 seconds.
- 1-day window: σ ≈ 2^56. Honest work is about 2^62 hashes, about 8 hours.
- 30-day window: σ ≈ 2^61. Honest work is about 2^67 hashes, about 10 days.

So the repair fits Applications 1, 2 and 4 in the outline (batch-scoped, short windows). It does not fit dead-man switches or liquidation fallbacks armed long in advance (Application 3).

**A design route the outline could take** [INFERRED, mine, not checked against attack]. Put the snitching layer per slot, not per ciphertext:
- In a per-epoch setup, validators run Strong-SSS-style sharing of one secret r_s per slot and publish `pk_s = ML-KEM.KeyGen(r_s)`, computed in MPC.
- Senders encapsulate to `pk_s` as usual, offline and with no extra work.
- Evidence is knowledge of r_s before finality. No sender knows r_s, so senders cannot frame anyone.
- The honest decoding work is paid once per slot and shared by all its ciphertexts.

Costs:
- an MPC key generation for every slot (round × outcome), which is heavy when there are many outcomes;
- ASIC decoding at each release;
- the release latency above;
- the judge problem of Attack 5, which this route does not solve.

## 3. Prior art

Tags: **[READ]** means I read the named sections in a local copy (the IACR mirror, as text under `dl/`). **[PART]** means abstract and introduction only. **[CLAIMED]** means known only from a citation or a search snippet. **[INFERRED]** means my own reasoning.

1. **Boneh, Partap, Rotem, "Accountability for Misbehavior in Threshold Decryption via Threshold Traitor Tracing", CRYPTO 2024, eprint 2023/1724.** The root's citation is correct (the eprint page says "major revision of an IACR publication in CRYPTO 2024"). [READ: abstract, §1, §1.1, §7]
   - Motivation: encrypted mempools where the decryption threshold equals the 2/3 consensus quorum. The bribe is "risk-free profit".
   - Model: black-box tracing of a stateless decoder.
   - Explicitly out of model: a stateful decryption service.
   - §7: the "trivial" scheme (per-party public-key encryption of Shamir shares, which is Construction A's shape) allows tracing at least t traitors from a stateless decoder.
2. **Boneh, Partap, Rotem, "Traceable Secret Sharing: Strong Security and Efficient Constructions", CRYPTO 2024, eprint 2024/405.** [PART: abstract] Below-threshold reconstruction boxes, traceable with black-box access.
3. **Goyal, Song, Srinivasan, "Traceable secret sharing and applications", CRYPTO 2021.** [CLAIMED, cited by 2024/405 and 2026/2418]
4. **Goyal, Jain, Partap, "Traceable Secret Sharing Revisited", EUROCRYPT 2026, eprint 2025/1980.** [PART: abstract, first page of introduction] Shows that "it is easy to build reconstruction boxes for which the tracing guarantees of all previous works fail."
5. **Das, Datta, Partap, Sasmal, Zhandry, "Optimal threshold traitor tracing", EUROCRYPT 2026.** [CLAIMED, cited by 2026/2273]
6. **Dziembowski, Faust, Lizurej, "Individual Cryptography", CRYPTO 2023, eprint 2023/088.** [PART: §1 including the TEE paragraph, Conclusion] Defines MPC-hardness, proofs of individual knowledge, and individual secret sharing. TEEs need "additional assumptions" (mining-rig hardware, or memory-hard hashes); this is left as future work.
7. **Dziembowski, Faust, Lizurej, Mielniczuk, "Secret Sharing with Snitching", CCS 2024, eprint 2024/1610.** The direct formal version of the outline's claim. [READ: §1, §1.1, §1.2, §2.1–2.4, §3.1, §4.3, §5]
   - Its applications section names Shutter-style encrypted mempools and reconstruction conditioned on events ("when an exchange rate … reaches a certain point").
   - Punishability holds for partial information too, so it covers decision-bit leakage.
   - Unframability holds even against a dealer.
   - Sharing requires MPC hash calls.
8. **Bormet, Dziembowski, Faust, Lizurej, Mielniczuk, "Strong Secret Sharing with Snitching", CRYPTO 2025, eprint 2025/1119.** [READ: abstract, §1, §1.1, start of §1.2] Adds colluder-side arbiters (insurance) and defeats them with self-punishment that cannot be told apart from real punishment. Removes the hash-in-MPC step from sharing, but sharing is still an MPC functionality.
9. **Chiang, David, Frederiksen, Mondal, Yeniaras, "Detecting Rogue Decryption in (Threshold) Encryption via Self-Incriminating Proofs", eprint 2024/794.** The threshold-decryption version, with encrypted mempools as the motivating case. [READ: abstract, §1–1.3, §2.3, §5.2 overview, §5.3 theorem statement, §6]
   - The proof shows that some key-share holder decrypted. It does not say which one ("we have not considered tracing the leakage to any specific party").
   - It assumes the encrypter does not frame.
   - Their public-ledger variant (PSIPE) forces the decrypter to publish a signature on chain, through witness encryption to a chain state.
10. **Fuchsbauer, Günther, Hoffmann, Pietrzak, Regen, "Individual Cryptography from Iterated Squaring", eprint 2026/2418.** [READ: abstract, §1, §1.1, §1.2, §3.4, start of §4, §4 discussion of T]
    - Secret sharing with snitching, and threshold encryption with self-incriminating proofs, where reconstruction is sequential.
    - Relies on a new knowledge assumption.
    - Not post-quantum. Not TEE-hard [INFERRED].
    - The encrypter acts as the dealer, so it is usable by an offline sender. It inherits the 2024/794 condition that the encrypter does not frame.
11. **Kelkar, Ganesh, Partap, Bonneau, Weinberg, "Breaking Omertà: On Threshold Cryptography, Smart Collusion, and Whistleblowing", CCS 2025, eprint 2025/1582.** The game-theoretic formalization. [READ: abstract, §1, §1.1, §1.2, §4.3, §5.1, §6 opening, §7, §8.1, §9.2, §9.3]
    - Smart collusion makes unconditional deterrence impossible.
    - The 1-whistle mechanism resists retaliation deposits up to (t−1)γ, and that bound is tight.
    - If what the servers leak about a query reveals nothing about it (blind signatures, anonymous credentials), whistleblowing is impossible.
    - The collusion value V must be bounded (§9.3).
12. **Gong, Kate, Maji, Nguyen, "Disincentivize Collusion in Verifiable Secret Sharing", eprint 2025/446** (EUROCRYPT 2025 per the note below) [PART: abstract]. **Gong, Henry, Psomas, Kate, "More is Merrier", IEEE S&P 2024** [CLAIMED]. **Gong, "A Note Comparing Three Incentive Designs Against Privacy-Targeted Collusion", eprint 2025/2024** [PART: abstract, §1]. Here evidence is a reported secret plus a burden on the accused to prove innocence in zero knowledge, so silence counts as guilt. Against strong coalitions (members trust each other), mechanisms "can only limit the size of coalitions".
13. **Kelkar, Babel, Daian, Austgen, Buterin, Juels, "Complete Knowledge: Preventing Encumbrance of Cryptographic Secrets", CCS 2024, eprint 2023/044.** [PART: abstract, §I, App. C parameters, Remark 5] Proves that one party knows a key unencumbered (TEE- or ASIC-based). Gives concrete ASIC and SGX hash rates. Notes that sequential functions are tricky against TEEs. It addresses a party selling its own key; it does not help one colluder snitch on another.
14. **Wu, "Slashable Secrecy for Witness Encryption over Ethereum Finality", eprint 2026/2273.** [READ: abstract, §1–1.3] A distinguishing advantage implies double- or surround-vote evidence (the private-fork problem). The evidence comes from a stipulated extraction interface, "not an algorithm available to every public observer", and the witness KEM is uninstantiated. Wu cites snitching, threshold traitor tracing and whistleblowing as related, and needs timely inclusion.
15. **Kiayias, Tang, "Traitor Deterring Schemes: Using Bitcoin as Collateral for Digital Content", CCS 2015.** [CLAIMED from search snippet] A leaked key or decoder reveals a collateral key. This is the earliest "self-enforcing collateral" form I found.
16. **ethresear.ch, "An Anti-Collusion Mechanism for Threshold Encrypted Mempools", 10 April 2025.** [PART: opening] Proposer commitments for Shutter. Wu says it leaves proposer–Keyper collusion unresolved.
17. **NIST MPTC console, previews updated 2026-11-04.** [READ: preview list] Threshold lattice PKE and KEM entries exist (Adamas, Amber, THQC, Holocron). I saw no timed-release or accountability entry. MiniMPC and Symphony offer threshold SHA and AES gadgets. Faster SHA inside MPC narrows the gap that hash-based MPC-hardness relies on. [INFERRED]
18. **Known but not checked:**
    - Canetti, Damgård, Kolby, Ravi, Yakoubov, "Deniable Secret Sharing", TCC 2025 (the opposite goal) [CLAIMED, cited by 2026/2418];
    - Bhattacharyya et al., "CCA-secure traceable threshold (ID-based) encryption", CCS 2025 [CLAIMED];
    - Bormet, Hofmann, Othman, "Traceable threshold encryption without a trusted dealer", ASIACRYPT 2025 [CLAIMED];
    - Li et al., "Accountable decryption made formal and practical", IEEE TIFS 2024 [CLAIMED];
    - D'Antona, Hoffmann, Pietrzak, "SPoCK", eprint 2026/738 [CLAIMED; text extracted, not read];
    - Daian et al., "Dark DAOs" and Miller et al., "Nonoutsourceable scratch-off puzzles" (CCS 2015) [CLAIMED, my own memory, not checked]. These are the TEE-collusion and pool-instability analogues.

**Consequence for the paper's novelty.** The accountability argument is not a new contribution. The new material would be:
- tying snitching to consensus-outcome slots;
- Attack 5 (the cartel is the judge, and evidence expires at finality);
- the cost bound in the exposure window, if worked out carefully.

## 4. The cold reviewer's question

**"Why can't the colluders just reconstruct inside MPC, so nobody ever holds anybody else's share?"**

They can. Against the outline as written they do not even need MPC: each validator decapsulates its own share of each ciphertext and passes that on. Such a share cannot be evidence, because the sender also knows it and anyone who knows K can fabricate shares.

The only known answer is individual cryptography: make decoding MPC-hard, so that someone has to see the inputs in the clear, and make those inputs the evidence. That rests on assumptions:
- hashing is slow inside MPC and TEEs, compared with an ASIC;
- for the sequential variant, a new knowledge assumption that is not post-quantum and, as far as I can tell, not TEE-hard.

It costs ASIC-scale honest decoding, which grows with how long ciphertexts wait. Even then, colluders can post retaliation deposits about t times larger than the whistleblowing deposit (Kelkar et al.). In our setting the colluders also control the chain that would process the evidence. So the paper should claim deterrence up to a stated retaliation budget, under the stated hardware and inclusion assumptions, and should not claim that collusion is unstable.

## 5. What I did not read

- Full technical sections of 2023/1724 (constructions, §3–6), 2024/405, 2025/1980, and the proofs in 2024/1610, 2025/1119 and 2026/2418. I read the definitions and overviews only.
- 2023/088 (DFL23) past §1 and the conclusion.
- 2026/2273 past §1. I did not read Table 1 or §4 on the extraction premise.
- 2025/1582 proofs (appendices) and §4.1–4.2 formalism.
- Kiayias–Tang CCS 2015. Not in the eprint mirror under a number I knew; ACM only.
- Goyal–Song–Srinivasan CRYPTO 2021; Das et al. EUROCRYPT 2026; BBF+25; BHO25; LLW+24; Canetti et al. TCC 2025; Gong et al. S&P 2024; Dark DAOs; nonoutsourceable puzzles; Dong et al. counter-collusion contracts (CCS 2017, from memory, not verified).
- SPoCK, eprint 2026/738. Text is in `dl/` but I did not read it.
- Whether any SSS or TSIPE scheme has a QROM proof. I did not check.

**Missing from the local mirror:** none of the eprints I looked up. 2023/088 and 2023/044 are stored as `2023/88.pdf` and `2023/44.pdf`. The Wu PDF was fetched from the Wayback Machine before the mirror was pointed out.

**Could not fetch:** Kiayias–Tang CCS 2015 full text (ACM). The Wayback Machine was offline for most of the session, and eprint direct downloads return a Cloudflare challenge.

Kagi searches used: 5.

Working files: `<scratch>` (text extractions, `*.plain.txt`).
