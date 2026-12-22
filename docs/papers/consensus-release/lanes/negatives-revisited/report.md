# Negatives revisited: which of our negative results were measured on a crude version of the idea

Research lane for ember, 21 December 2026. Read-only on all repositories. Nothing here is implemented or proved.

**Tags.**
- [READ source, lines a–b of N] means I read those lines of the extracted text in this lane.
- [RAN] means a script in `scripts/` was run; output is beside it.
- [INFERRED] means my own reasoning or arithmetic, checked by nobody.
- [RECALLED] means from memory, not opened in this lane. Treat as a pointer.
- [SNIPPET] means a search-result snippet only.

**Scope changes from the root during the lane.** Item 3 (packing) was dropped because it has its own lane. Item 4 was re-aimed at designs whose total communication per decision is deeply subquadratic with sparse connectivity. A cross-cutting axis was added: privacy against 2f or more, with the dishonest-majority trade examined for each primitive (§9).

**Symbols.** n validators, f < n/3 Byzantine, quorum 2f+1. φ is a static corrupt fraction. A, B, C1 are the constructions of the outline and of pqtr.

---

## 0. Verdicts

| # | Negative | Version that was tested | Verdict | Strongest version found |
|---|---|---|---|---|
| 1 | DPF anonymous submission, "25.8 GB of AES per server per round" | one DPF write per sender over S ≈ M slots, 1.5 kB B-sealed cell, AES expansion, two servers | **Artifact as a cost objection at M = 4,096; real structural cost for any self-placed write; the trust model was the real problem** | a shuffle, not a DPF. For privacy beyond n/3: an any-trust chain of 26–69 hops with linear work, safe to abort and retry because the cells are sealed (§1, §8.4) |
| 2 | Shared-randomness compression at q = 3329 | one shared u for all n recipients, ML-KEM-768 parameters, unchecked keys | **Real bound at q = 3329** (hint counting). mmCipher is the right fix for that shape | two lateral routes: a B-outer plus compact-inner hybrid (8.9 kB at n = 100, FIPS floor at f, compact layer to 2f), and dealer-sampled slot keys (k stock ML-KEM encapsulations, about 30 kB flat in n) (§2, §8.3) |
| 3 | Packing | — | dropped (own lane) | — |
| 4 | Sampled, probabilistic and recursive designs | honest-majority *computing* committees (845–2,600 members), under a threshold definition ember never set; recursion not run | **Artifact** | three separate uses of sampling, each with its own size: one-shot dealers (≈ 400), any-trust generators (26–69), linear-only holders (600–1,200). In L14's own model the flat design loses to sparse dealing from n ≈ 2,000, with no recursion (§4, §8.2) |
| 5 | D2 linear stretch; PCG-sourced bits | k ≤ 768 seeds broken; k = 1,536 open. PCG route judged blocked for GF(3329) | **D2 stays open, and is no longer worth pursuing. The PCG blocker was an artifact** | QA-SD gives programmable OLE correlations over any F_q with q > 2. The additive committee is the route to 2f-private generation at about 41 kB per member per key online. 2026/1948 Cor. 6 is not that route (it is t < n/2) (§5) |
| 6 | One-message C1′, Barrier B | one pre-published syndrome per pool | **Artifact of the single-nonce shape** | publish a matrix of 1 + 48 syndromes per pool and combine them with a short Gaussian vector from the random oracle. The simulator programs a lattice trapdoor into the nonce matrix. This is Ringtail's proof technique, under MLWE and Hint-MLWE (§6, §8.1) |
| 7 | Hidden committees (HSW25) under self-selection | sender-sampled committee, members recognise themselves by trial decryption | **Real bound for the black-box-PKE silent-setup family**: bribery cost ≤ ciphertext bytes / 1.1 kB | hiding membership from the members needs an outer layer keyed to the release event. Against static corruption the same idea with global backup (§8.3) gets 26–28 keys instead of 800 (§7) |

**Three reopened directions, in the order I would pursue them** (§8):
1. **One-message release for unpredictable identities** by a nonce matrix (§8.1). It removes the reason C1 has two identity-dependent phases. Cost: 49 narrow dealings per pool instead of one wide one, and about half a bit of modulus.
2. **Sparse one-shot dealing** (§8.2). Each random sharing is dealt by about 400 self-selected validators who speak once and erase. Every validator still receives. Per-validator cost per key becomes flat in n in L14's model: 220 B at n = 10⁴ against 920 B, 48 B at n = 10⁵ against 7.5 kB.
3. **Dealer-sampled slot keys** (§8.3). No MPC. Stock FIPS 203 for the sender. Ciphertext 30–76 kB independent of n. Privacy: fewer than k′ of the sender's k sampled makers corrupt, and fewer than the storage threshold (up to 2f+1) colluding validators. The open point is verifiable dealing.

---

## 1. DPF and FSS anonymous mempool submission

**Version tested** [READ L24 report, about 560 of 577 lines; lane W notes, lines 229–285, 510–570, 698–845 of 881].
- Every sender writes its whole cell through a distributed point function over S ≈ M slots. Each server expands each write over all slots: M²·L bytes of AES per round.
- L = 1.5 kB, the B-sealed cell (1,104 B of it is the KEM header) [READ L24 §5.3].
- Two servers, one-of-two trust.

**Why that version fails, and what the number is.**
- 25.8 GB at M = 4,096 is 6.5 core-seconds at 3.9 GB/s [RAN `model.py` §6; L24 says the same in its own text: "seconds, not hours"]. The cost objection only bites at M = 65,536 (6.4 TB) or at L = 112 kB.
- The reasons L24 gave for rejecting it are the right ones, and none is the byte count: two-server trust; a single server can invalidate one sender's write and watch what goes missing; collisions force linkable retries; write access control has no cheap post-quantum form [READ lane W Part 8].

**What is structural and what is not** [INFERRED].
- *Structural.* If the sender chooses its own position, every server must do work proportional to S·L for that write. A server that skips a slot learns the write is not there. This is the write-side twin of the linear-work bound for PIR without preprocessing. Square-root keys, tensor layouts and verifiable DPFs shrink the upload and the pseudorandom-generator work, never the S·L pass.
- *Also structural.* L bytes of every cell must go through the oblivious mechanism. I tried the split "anonymise a 32-byte key, send the payload in the clear under that key": any public path from an identified upload to an opened payload is a link. It does not work.
- *Not structural: AES.* With shares that multiply locally (replicated or Shamir), the per-slot work is share arithmetic at memory bandwidth. ember's own three-custodian measurement shows the size of this: a tensor read at 2¹⁶ × 2¹² took 0.18 s against 1.57 s for the one-dimensional scan, 8.7× [READ `hfhss/notes/hss-ram.md` lines 150–152]. Blinder is this layout over Shamir shares.
- *Not structural: L = 1.5 kB.* If the batch is secret-shared to the validators and opened by them, the cell needs no KEM header. L falls to the transaction body. At a guessed 300 B that is 5 GB at M = 4,096 and 80 GB at M = 16,384 [RAN]. This is also the non-inclusion property L24 noticed in its §5.5: an item that is not admitted is never unmasked.
- *Not structural: S ≈ 2.7 M and retries.* A sender's position in the shuffled admission-key list (L24 §5.2) can be its slot. Then S = M and nothing collides. But a public slot can be aimed at, so writes need an access check. Over honest-majority shares that is one more shared product against a per-slot secret left shared by the mint [INFERRED, not designed, not checked against the PACL flaw lane W cites].
- *The only way under M·S·L* is to stop self-placing: a shuffle. Or to shrink the anonymity set: buckets of B cost M·B·L (1.6 GB at M = 4,096, B = 256) and each sender hides among B.

**Strongest versions, by what is wanted.**

| Want | Design | Work per server per batch, M = 4,096 | Rounds | Privacy bound, and where it comes from |
|---|---|---|---|---|
| constant rounds, robust, threshold over all validators | Blinder layout, slots from the key list, secret-shared bodies | 5 GB of share arithmetic at L = 300 B; 25 GB at 1.5 kB | O(1) | t < n/4: a degree-2t product must be robustly decoded, n ≥ 4t+1. Not a privacy limit |
| same, larger M | RPM variant 3 (square lattice, q = 15 layers of √M-sized permutation matrices) | 5.9 GB at 1.5 kB; 377 GB at M = 65,536 [RAN from the M^1.5·L·q formula] | O(q) ≈ 15–30 | t < n/3 robust, t < n/2 with abort [READ lane W §4.3] |
| linear work, privacy beyond n/3 | any-trust chain: k sequential permuters over a secret-shared or layered batch | k passes of M·L: 160 MB of hop traffic at k = 26 | k | all k hops must collude. k = 26 for 2⁻⁴¹ at φ = 1/3, 69 for 2⁻⁴⁰ at φ = 2/3, or the deterministic 2f+1 = 67 [RAN §1] |

- L24's tier 2 used the switching network (144 rounds, at least 47 s). RPM variant 3 is in L24's own table with O(q) rounds and was not costed as the batch venue. It should be.
- The any-trust chain is the row that answers "privacy good enough for congress". See §8.4 for why abort-and-retry is harmless there.

**Verdict.** The 25.8 GB figure is an artifact as an objection. The M·S·L law for self-placed writes is real. The mempool's best anonymity mechanism is a shuffle; DPFs belong on the read side, as L24 already says.

**Next.**
1. Cost RPM variant 3 at n = 100 with an optimised kernel; lane W's 10 s figure is scaled from a general-purpose MPC framework at 3 parties.
2. Write the abort-and-retry argument of §8.4 as a game.
3. Read what L24 did not: cMix, Atom's trap messages, randomised partial checking, Riffle. I did not read them either. From memory, cMix moves all public-key work to a precomputation phase and Atom's traps give per-hop accountability from a CCA-secure KEM and commitments alone [RECALLED]. If that is right, a k-hop chain needs no 1.1 kB header per hop per cell (29 kB at k = 26 otherwise [RAN]).

---

## 2. Shared-randomness compression for construction A

**Version tested** [READ pqtr-a.md lines 111–211 of 324; L17 report lines 1–175 of 372]. One shared u = Aᵀr + e₁ for all n members at ML-KEM-768 parameters, per-member v_i, keys unchecked. Broken two ways: three rogue keys recover r; 1,024 opened honest keys recover r by least squares.

**Why it fails, in one line.** Each opened key gives 256 linear measurements of the shared (r, e₁) with signal standard deviation about 47, and q/4 = 832 leaves no room for noise that hides them.

**Is that a real bound at q = 3329?** Yes, for this shape [INFERRED].
- Flooding must outweigh the signal by about √(hints/unknowns). At 1,333 opened members that is a factor near 15, so a standard deviation near 700, and correctness wants six of those under 832.
- Rounding instead of noise does not escape. If the per-member component is a rounded or reconciled function of ⟨b_i, r⟩, an opened member knows the inner product to within about ±150 and sees which side of a rounding boundary it fell on. That is a linear inequality on (r, e₁) for roughly a third of the coefficients: of the order of 10⁵ inequalities in 1,536 small unknowns at n = 2,000. I did not run this; I expect linear programming to finish it.
- Small groups sharing one u (G ≈ 10) survive the hint count with a security loss I estimate at the order of ten bits, and give about 5×. They still need a common matrix per group (so not FIPS 203 key generation) and they still fall to one rogue key per group. Dominated by mmCipher's 14–17×.

**Strongest versions.**
1. **mmCipher at q ≈ 2²⁵ with key proofs** [READ L17 §1]. Unchanged from L17: 7.8 kB at n = 100, 129 kB at n = 2,000.
2. **Hybrid: one B-style outer layer, compact inner layer** [INFERRED]. Encrypt the compact ciphertext under the slot's threshold ML-KEM key. Size 166 + 1,088 + 1,280 + 64·n: 8.9 kB at n = 100, 131 kB at n = 2,000 [RAN §7].
   - Against f colluders the guarantee is stock FIPS 203 and does not depend on mmCipher's newer assumption, its parameters or the key proofs.
   - Between f+1 and 2f colluders it rests on the compact layer.
   - This is the one arrangement I found where "FIPS 203" and "privacy against 2f at small size" both hold, each for its own range.
3. **Stop compressing; use fewer keys** (§8.3). k stock encapsulations to sampled dealt keys: 28–76 kB, flat in n, fully FIPS 203 on the sender's side.
4. **Header reuse** [INFERRED, trivial]. A sender that sends many items to one slot wraps one key to the roster once and reuses it: 112 kB once, then 48 B per item.

**Verdict.** Real bound for the tested shape. The negative should read "no FIPS 203-compatible shared-randomness compression", not "no small ciphertexts with a 2f threshold".

**Next.** Size the calendar well-formedness proof L17 left unsized, since routes 1 and 2 both need it. State the hybrid's game: static, two corruption ranges.

---

## 4. Sampled, probabilistic and recursive designs

**Version tested** [READ L14 report, all 469 lines; `cost_beyond_n2.py`, all 170 lines].
- One use of sampling only: a committee that *runs the multiplication protocol*, so it needs an honest majority with a gap. That is 845 members at a 0.45 threshold and 2,545 at 0.40.
- It was then rejected by the sentence "fails the 'threshold a fraction of all stake' requirement". ember's clarification is that scale-free meant deeply subquadratic with sparse connectivity, not a threshold definition.
- X5 (two-level recursion) was a prediction: "crossover above 10⁵". Not run.

**Why the tested version looks bad.** It asks the sample to do the most demanding job. Sampling has at least three jobs, and they need very different sizes [RAN `model.py` §1, §2; `degrade.py`]:

| Job | What the sample must satisfy | Size at φ = 1/3, 2⁻⁴⁰ | At φ = 2/3 |
|---|---|---|---|
| any-trust generation or mixing | not all members corrupt | 26 | 69 |
| one-shot dealing with extraction | corrupt dealers below the number discarded | about 400 (198 outputs per 400 dealings) | no extraction possible |
| holding and releasing (linear only) | corrupt ≤ p and honest ≥ r, with r > p | 600 (ramp width 32), 800 (74), 1,200 (166) | impossible together with liveness at 1/3 |
| computing with an honest majority (L14) | corrupt < 0.45 c | 845 | impossible |

**Under several readings of "scale-free".**

| Reading | Who meets it | Adversary it survives |
|---|---|---|
| total bytes per key independent of n | sampled generation plus sampled holders: about 1.7 MB per key at any n, model with one guessed constant [RAN §4]. Flat A is 0.82 MB at n = 100, 9.2 MB at 10⁴, 751 MB at 10⁵ | static, or slow relative to a batch |
| per-validator bytes per key bounded, sparse fan-in | sparse one-shot dealing (§8.2): 509 B at n = 2,000, 220 B at 10⁴, 48 B at 10⁵ | adaptive with erasures, if dealers self-select privately |
| ciphertext and sender work independent of n | dealer-sampled slot keys (§8.3): 30 kB | adaptive with erasures for the makers; storage threshold is over all validators |
| release traffic O(1) per validator | already there: one combiner posts a key that checks itself (L14 X2) | any |
| graceful degradation | every sampled design has a curve instead of a cliff (below) | static |

Graceful degradation, log₂ of the probability that privacy fails [RAN `degrade.py`]:

| Design | φ = 0.25 | 0.33 | 0.40 | 0.50 | 0.67 |
|---|---|---|---|---|---|
| any-trust, 26 members | −52 | −41 | −34 | −26 | −15 |
| any-trust, 69 members | −138 | −109 | −91 | −69 | −40 |
| holders, c = 800, bound 363 | −118 | −40 | −10 | 0 | 0 |

Any-trust samples degrade slowly. Threshold samples fall off a cliff just past their design point. That is the reason to put any-trust samples on the privacy-critical step and keep the threshold over all validators wherever it is affordable.

**The X5 crossover, run** [RAN `model.py` §3; L14's formulas and constants, copied].

| n | flat design A, per validator per key (of which link overhead) | sparse dealing, per validator per key |
|---|---|---|
| 100 | 8.2 kB (5 B) | 12.8 kB (my sampling bound is wasteful when the sample is everyone) |
| 2,000 | 553 B (107 B) | 509 B |
| 10⁴ | 920 B (533 B) | 220 B |
| 10⁵ | 7.5 kB (5.3 kB) | 48 B |

- The n² terms in L14's model are the all-to-all dealing links and one all-to-all check. Both go away if dealing is done by a sample. No recursion is needed, and the crossover is near n = 2,000, not above 10⁵.
- L14's "above 10⁵" is probably right *for recursion with honest-majority groups*: each top-level element becomes a group sharing and each top-level product a group protocol. I did not build that model, because the cheaper fix made it moot [INFERRED].
- Both columns are model output with L14's unmeasured constants (active factor 2, 32 B of framing, 12 rounds).

**The brain analogy, taken literally** [INFERRED].
- *Sparse random fan-in.* Each validator hears from a few hundred dealers per run, not from everyone. This is §8.2.
- *Assemblies per task.* A slot's key is made by 26–69 sampled members and, if total cost must be flat, held by about a thousand.
- *Redundancy instead of agreement.* The sender spreads a key over k independently dealt slot keys and tolerates a few bad ones (§8.3). No protocol makes the k dealers agree on anything.
- *Local computation, one aggregation step.* Release is one message per holder to one combiner, and the result checks itself.
- *What the analogy does not give.* A neuron cannot be bribed after the fact. Every sampled design here has a visible, small set whose corruption breaks one key.

**What survives which adversary** [READ King–Saia arXiv 1002.4561, abstract and theorem statements, about 80 of 923 lines; Boyle–Cohen–Goel arXiv 2002.02516, Table 1 and about 30 other lines of 4,044; the rest SNIPPET or from L14's table].
- *Static corruption:* every design above.
- *Adaptive, with erasures, roles that speak once:* one-shot dealers and makers. A member is unknown until its single message is out and holds nothing afterwards.
- *Adaptive against a visible committee that keeps state:* nothing smaller than the corruption budget survives. Holder committees and multi-round generation committees are in this class. Hiding them is YOSO role assignment, which has no practical post-quantum form at φ = 1/3 [READ L14 §1.2].
- *Agreement itself.* King–Saia: Byzantine agreement against an adaptive adversary with Õ(√n) bits per processor, private channels, no other cryptography, polylogarithmic rounds. Boyle–Cohen–Goel: Õ(1) bits per party, but static, with SNARKs or a trusted PKI; their Table 1 lists the adaptive subquadratic protocols as all needing a trusted PKI. The chain already pays for agreement once per block, so these matter only if the chain's own vote path is to be made sparse.
- *Sparse-network MPC.* Communication locality polylog(n): Boyle–Goldwasser–Tessaro for static adversaries, Chandran et al. for adaptive t < n/2 in a hidden-graph model [SNIPPET]. These are feasibility results built on FHE and NIZKs; I found nothing concrete or post-quantum at our sizes.

**Verdict.** Artifact. The tested committee was the most expensive kind, and the definition that excluded it was not ember's.

**Next.** Put sparse dealing into `cost_beyond_n2.py` properly (sample exactly, share one dealer set per batch) and into pqtr's active engine as an experiment at n = 2,000. Control: bytes per validator per key do not rise from n = 2,000 to n = 4,000.

---

## 5. D2 linear stretch, and PCG-sourced bits

**Version tested** [READ L25 report lines 16–54, 97–150, 252–406 of 406].
- D2: derive the 6,144 square-root inputs as public linear combinations of k dealt sharings. k ≤ 768 is broken by the public key. k = 1,536 leaves binary-error LWE at 8 samples per dimension in a structured subspace.
- PCG-sourced bits: judged to need an additive committee, and blocked by "a PCG for OLE over a 12-bit prime field ... X²⁵⁶+1 does not split into linear factors modulo 3329, so the ring-LPN construction ... does not apply directly".

**D2.** I did no cryptanalysis. The verdict stands: open, non-standard. I would stop pursuing it. Its only purpose was to get from 21 kB to 10 kB at privacy f, and both sparse dealing and packing reach further without a new assumption.

**The PCG blocker is an artifact.**
- Quasi-abelian syndrome decoding gives programmable PCGs "for OLE's over any field F_q with q > 2", by working in a group algebra that "is isomorphic to a product F_q × ··· × F_q of N copies of F_q for arbitrary small q > 2" [READ eprint 2023/845, lines 38–41, 240–244 of 3,211]. For q = 3329 the group is (Z/3328)^d, so one seed pair gives 3328² ≈ 1.1·10⁷ correlations at d = 2 [INFERRED from line 597].
- The same paper states the multi-party consequence: N-party computation over F_q with silent preprocessing and 2·N·s field elements online for s multiplications [READ lines 287–296].
- ember's `matpcg.rs` is this assumption family (twisted QA-SD, eprint 2026/2298), built with vector DPFs over cuckoo buckets, with a trusted dealer and unverified parameter transfer [READ `hfhss/notes/rss-pcg.md`, all 129 lines]. The substrate exists in the workshop; distributed seed generation does not.

**Is "an additive committee of 2f+1 with silent pairwise OLE" the route to full quorum?** Yes for privacy, with three corrections.
1. **2026/1948 Cor. 6 is not it.** That corollary is for t = (n−1)/2, needs |F| ≥ 2^κ, and carries a broadcast term of n⁶ [READ eprint 2026/1948, abstract and lines 2745–2775 of 4,643]. It is honest-majority computation with guaranteed output from pairwise OLE. It cannot give privacy against 2f > n/2.
2. **The additive protocol's online cost is the same as today's.** Two openings per bit through a collector, about four elements per bit per member: 41 kB per member per key [RAN §5], against 38.5 kB for the f-private protocol as built and 0.38–1.9 MB for L12's OT-based G2. Silent OLE removes the cost difference between f-private and 2f-private generation.
3. **What it costs instead.** Pairwise seeds: N−1 per member, so 66 at n = 100 and 1,332 at n = 2,000, each needing a two-party seed-generation protocol per batch. That quadratic setup is where a *sampled* any-trust committee helps: 26–69 members at any n, at the price of a static (or slow-adversary) guarantee during generation, followed by a degree-2f resharing to everyone.

**What blocks it** [INFERRED].
- Malicious, dealer-free seed generation for QA-SD over F_3329. Not built anywhere I looked.
- Authentication over a 12-bit field: MACs in an extension field, or repetition.
- Identifiable abort. Key generation has no private inputs, so L12's remedy applies: a failed batch is opened completely and the first deviation found by public computation.
- Abort after the public key is visible lets the adversary pick among candidate keys at one burned validator per pick. That biases the public key; it does not reveal the secret key. It matters for beacon use, not for encryption.
- The resharing step to degree 2f costs each validator at least 800 elements per key (the ramp bound with zero slack), so about 1.2 kB per dealer per key. With 26 dealers that is 31 kB per validator per key. Pairwise-PRF shares for 2f of the positions cut it by two thirds.

**Verdict.** D2: survives as an open question, deprioritise. PCG-sourced bits: reopened; the field obstacle was an artifact, the real obstacles are engineering.

**Next.** Read eprint 2023/845 §5–6 and 2025/1223 for seed sizes and expansion time at q = 3329, and replace the 2 MB per seed pair that §4 of my model guesses.

---

## 6. One-message C1′ and Barrier B

**Version tested** [READ L22 report lines 16–41, 123–141, 278–362 of 514; L20 audit lines 211–221 of 322; pqtr `docs/c1/definitions_and_games.md`, all 147 lines; `IDEAS.md`, all 70 lines].
- C1′ publishes one syndrome per pool, w = p₀ + Â·p₁, before the identity is known, and derives the identity column's contribution publicly.
- Barrier B: a released key then satisfies a relation with w that does not depend on the identity, so a simulator without a trapdoor must know at dealing time which identity the pool will serve. Guessing costs a factor per pool, and the factors multiply.

**Why the barrier holds for that version.** It is the same obstacle that stops a Schnorr-type threshold signature from having a message-independent first round with one nonce. L22's list of failed routes all keep a single syndrome.

**The version that escapes it.** Ringtail states the obstacle and its way out in terms that match Barrier B line for line [READ eprint 2024/1113, lines 800–885 of 1,916]:
- the obstacle: "the simulator needs to know ahead of time the query to the random oracle that corresponds to the actual transcript ... for k queries, this guessing translates into a loss of Q_u^k";
- the way out: "Our simulator programs a lattice trapdoor directly into the matrix D_{h,1}, which allows us to simulate signatures by pre-image sampling the vector u ... no guessing is needed";
- the assumptions: D_{h,1} = A·R_h + E_h is first made uniform under Hint-LWE, with R_h·u + r* as the leakage, then swapped for a matrix with a trapdoor.

Transposed to C1 [INFERRED; worked out in §8.1]: deal 1 + d̄ perturbations per pool, publish all their syndromes W = [w₀ | W₁] at dealing time, and at release use w_id = W·(1, u_id) with u_id a short Gaussian vector from a random oracle on (pool, identity, W). Release is one local message, linear in pre-dealt shares with public coefficients. Barrier B's three premises all hold, and its conclusion fails, because the relation between the published data and the released key now depends on the identity through u_id, and the simulator can choose u_id after the fact.

**So Barrier B, as stated in L22 §4, is too wide.** It is a barrier for one syndrome per pool. The correct statement is: with one pre-published syndrome, no trapdoor-free reduction; with a matrix of about k·log_b q of them, the standard reduction goes through with the trapdoor placed in the nonce matrix, not in the master matrix.

**Other escapes, for completeness.**
- *Slot-bound identities* (L22 §3.1). Unchanged; still the cheapest when the identity is a function of the slot.
- *Two nonces and a one-more assumption.* The FROST shape with unit-norm coefficients needs only two perturbations per pool, which C1-Fork2 already deals. Its signature analogue is proved from algebraic one-more MLWE, and algebraic one-more MISIS is now known to follow from MSIS and MLWE [READ eprint 2025/436, abstract only]. But these are unforgeability statements. L22 is right that nothing turns "cannot forge a key for id*" into "ciphertexts to id* are hidden". I tried the quantum route (a decryption oracle for the fixed target is a one-bit oracle, and Regev's step needs to uncompute the whole LWE secret) and it does not go through [INFERRED].
- *A reduction that knows the secret key* (the linear-hash-function technique of Chairattana-Apirom, Tessaro and Zhu [READ eprint 2024/467, lines 1–260 of 2,449]). It proves unforgeability from MSIS by witness indistinguishability, with 258 kB signatures. Same gap: it never reaches a game without the key, which hiding needs.

**Verdict.** Artifact of a crude instantiation. The construction changes (many nonces), and the proof strategy is published and standard.

**Next.** §8.1 lists the proof obligations. The first check is whether Ringtail's "offline oracle must know the signing coalition" caveat disappears when perturbations are jointly dealt Shamir sharings, as I believe it does.

---

## 7. Hidden committees (HSW25) under self-selection

**Version tested** [READ eprint 2026/1826 lines 1169–1260 of 4,466; eprint 2025/1384 abstract only; L19 report lines 122–183 of 263].
- The encryptor samples M ≪ t members, shares the message among them and encrypts each share under an anonymous public-key scheme. Members find their component by trial decryption.
- Attack: a contract that pays for "a partial decryption that is not ⊥" makes exactly the members sell. Cost: the inner threshold, not t.

**Why it fails.** Two facts together: few parties suffice, and each can tell, alone and before release, that it is one of them.

**Is there a variant with sublinear ciphertexts and without the attack?** Within schemes that use validators' individually generated keys as black-box encryption keys: no, and I think this is a bound, not an accident [INFERRED].
- A ciphertext of size C involves at most C / 1,088 B key holders. Whoever can open it must hold keys for a qualifying subset of those. So the number of parties that must be bought is at most C / 1.1 kB.
- Layering (wrap each component to a second random validator who must peel it first) multiplies bytes and bribes by the same factor.
- Hiding membership *from the members themselves* until release needs a key that no small set holds before release. That is a jointly generated slot key: construction B or threshold ML-KEM. With it as an outer layer, a briber must first get f+1 colluders to open the outer layer and then buy the inner members. That is a sum, not a new threshold.
- Schemes that escape the bound do exist, but not from black-box PKE: silent threshold encryption from pairings has constant ciphertexts at an exact threshold; the lattice versions have no parameters [READ L17 §0 item 3].

**What the stateless model changes** [INFERRED]. In our setting validators release a per-slot seed at finality without looking at ciphertexts. The attack therefore applies only to *early* release. And a member need not know it is a member for the scheme to work. That does not remove the attack (it can still trial-decrypt), but it means nothing in the honest protocol depends on self-identification.

**Against static corruption the idea is much better than HSW's numbers suggest.** HSW needs its inner threshold to serve both privacy and liveness, so M is in the hundreds to thousands (for privacy against 0.45 and liveness against 1/3 a threshold sample first becomes feasible between 800 and 1,200 members, so about 1.3 MB of components [RAN §2]). If each sampled key is *backed up at the global quorum* (§8.3), liveness no longer depends on the sampled members, the inner threshold can be nearly all-of-k, and k = 26–28 suffices: 30 kB.

**Verdict.** Real bound against bribery for this family: bribery cost per ciphertext byte is at most one validator per 1.1 kB, the same as construction A. Artifact against static corruption: the size was driven by coupling liveness to the sample.

**Next.** State the bound as a lemma for "ciphertexts that are tuples of encapsulations to independently generated keys" and check it against HSW25's actual scheme, which I did not read past the abstract.

---

## 8. The reopened directions, worked out

### 8.1 C1″: one post-decision message for any identity

All [INFERRED] unless tagged. Notation as in pqtr `docs/c1`.

**Dealing, per pool π.**
- As now, a wide perturbation p⁽⁰⁾ = (p₀, p₁) with V3S proofs.
- New: d̄ narrow perturbations P = (p⁽¹⁾ … p⁽ᵈ̄⁾), each (p₀⁽ʲ⁾, p₁⁽ʲ⁾) at width σ_E ≈ 6, dealt the same way.
- Validators exchange syndrome shares and certify W = [w₀ | W₁], with w₀ = p₀⁽⁰⁾ + Â·p₁⁽⁰⁾ and column j of W₁ equal to p₀⁽ʲ⁾ + Â·p₁⁽ʲ⁾. This is L22's "agree on w at dealing time", for 1 + d̄ columns.
- No p₃. The identity column uses C1′'s public x_id.

**Release for identity id on pool π, one message.**
- u = Gauss_σu(H_u(π, id, W)) ∈ R^d̄, short.
- w_id = w₀ + W₁·u + H₂(id)·x_id. Then (c₀, c₁) = Decomp_β(t_pub − w_id) as now.
- Validator i sends z₀,ᵢ = [p₀⁽⁰⁾]ᵢ + Σⱼ uⱼ·[p₀⁽ʲ⁾]ᵢ + [S′]ᵢ·c₀ and the same for z₁. Every term is a local linear combination of shares it already holds.
- Combine and check as now. The key is (z₀ + c₁, z₁, c₀, x_id).

**Why the simulator no longer needs the identity at dealing time.**
1. W₁ = [I | Â]·P is a module-LWE sample matrix with secret p₁-parts and error p₀-parts. Under Hint-MLWE, with P·u as the leakage, the honest dealer's contribution is indistinguishable from uniform.
2. Swap it for a matrix carrying a gadget trapdoor. Adversarial dealers' contributions are known to the simulator (it holds enough honest shares to reconstruct what they dealt), so the sum still has a known trapdoor.
3. On a release query for (π, id): sample c₀, c₁, z₁ from their distributions, set w* = t_pub − H₂(id)·x_id − β·c₀ − c₁, solve for z₀ from the key relation, and sample u as a Gaussian preimage with W₁·u = w* − w₀. Program H_u.
4. No step uses S. The remaining hybrids are C1's own.

**Parameters, from Ringtail's 128-bit row** [READ eprint 2024/1113 Table 2]: d̄ = 48, σ_E = 6.1, log₂ σ_u = 27.2, mask width 2³⁷·³, q ≈ 2⁴⁸.
- The combined narrow part has per-coefficient standard deviation about 2³⁶·⁶ [RAN §8]. C1's dealt perturbation width is 2³⁷ to 2⁴⁰ [READ `docs/c1/parameters.md` table]. So the effective mask grows by about half a bit. The ciphertext should not move.
- Dealing grows from 1 to 49 perturbation vectors per pool. With L22's public-coin extraction that is about 74 dealings' worth of shares per pool instead of 1.5; at Profile T's 5–10 KiB per validator per pool for 3–6 dealings, I expect roughly 60–250 KiB per validator per pool. This is the cost.
- A larger gadget radix halves d̄ and squares σ_u. The trade is open.

**What it buys.**
- Content identities, (height, block digest), get one message after decision instead of two phases. Profile T's "one extra pool per height for content identities, ω after decision, then ζ" becomes ζ only.
- The pre-finality syndrome exchange disappears from the vote path, and with it the rushing attack that C1-Commit exists to stop.
- Forks: two identities on one pool give two different u, so two different effective perturbations. Whether that is as good as C1-Fork2 needs checking; a fork gives the adversary two linear combinations of 49 perturbations plus two multiples of S.

**Proof obligations.**
1. The static secrecy game with one release per pool, restated for the matrix W.
2. The Hint-MLWE step with hints P·u for adversarially influenced u (the adversary chooses id after seeing W; u is a random-oracle output, so this is the standard programmed setting).
3. Min-entropy of w_id so that programming never collides (Ringtail has this lemma).
4. The sum-of-dealers trapdoor, including a rank check on W₁.
5. Robust agreement on W at dealing time.

**Risk.** I read Ringtail's overview and parameters, not its appendix proof. Its scheme uses additive per-signer nonces with pairwise masks; ours uses jointly dealt Shamir sharings. I believe that simplifies step 4, but that belief is the first thing to test.

### 8.2 Sparse one-shot dealing

All [INFERRED]; numbers [RAN `model.py` §3].

**Change.** In the all-validator packed protocol, each run of random-sharing generation is dealt by g ≈ 400 validators, not by all n. Extraction keeps g − t_D outputs, where t_D bounds the corrupt dealers except with probability 2⁻⁴⁰ (202 of 400 at φ = 1/3, so 198 outputs per run). Every validator receives a share from every dealer. Collectors and the storage sharing are unchanged.

**Why it is safe to sample here and not elsewhere.**
- A dealer speaks once and then holds nothing. With private self-selection (a verifiable random function) and erasure, an adaptive adversary learns who dealt only after the dealing is sent.
- The recipients are everyone. There is no small set that holds secrets.
- With public sortition instead, an adversary must corrupt more than 202 named validators before one run to break that run.

**Effect.** Per-validator fan-in falls from n to g. The n² framing term becomes n·g. Per-validator payload per output rises from 1.5 to 2.0 elements. Net: flat or better from n ≈ 2,000 (table in §4).

**Needs.**
- A post-quantum verifiable random function for private self-selection, or acceptance of the weaker public-sortition statement.
- The chain fixes which dealings count (a commitment per dealer per run).
- A re-derivation of the dealing checks for a sampled dealer set.
- At n = 100 it is pointless; g would be everyone.

### 8.3 Dealer-sampled slot keys (call it A′)

All [INFERRED]; numbers [RAN `model.py` §7, `degrade.py`].

**Idea.** ML-KEM keys cannot be added, so an any-trust committee cannot generate one key without MPC. But a *sender* can combine keys: encapsulate to k keys and share the payload key across them. So let single validators generate keys alone, back each key up at the global quorum, and let the sender sample.

**Protocol.**
1. Per slot, H makers (64–128, by sortition) each run stock ML-KEM key generation from a 64-byte seed, Shamir-share the seed among all n validators at degree D ≤ 2f with hash commitments, post the encapsulation key, and erase.
2. Validators acknowledge. A key with a quorum of acknowledgements is usable.
3. A sender picks k usable keys of the slot at random, shares a payload key k′-of-k across them, and sends k stock encapsulations: 166 + 1,088·k bytes.
4. At finality every validator releases its shares of the slot's H seeds. Anyone rebuilds each seed, regenerates the key pair, checks it against the posted key and decrypts.

**Sizes.** k = 28: 30.6 kB. k = 42: 45.9 kB. k = 71: 77.4 kB. Independent of n. For comparison A is 112 kB at n = 100 and 2.24 MB at n = 2,000. Per slot each validator receives and later releases H small shares: about 13 kB in and 8 kB out at H = 128, with a guessed 100 B per share.

**Privacy.** Broken only if the adversary holds k′ of the sender's k makers' keys, each obtained either from the maker or from D+1 validators' shares.
- Static, with D = 2f: needs 2f+1 colluding validators, or k′ corrupt makers among the k sampled. For k = 28, k′ = 26: 2⁻³⁴ at φ = 1/3, 2⁻¹⁹ at φ = 1/2. For k = 71, k′ = 69: 2⁻⁹⁹ at 1/3, 2⁻⁶⁰ at 1/2, 2⁻³² at 2/3.
- Adaptive with erasures: an honest maker holds nothing after dealing.
- Bribery: k′ makers who did not erase. That is the §7 bound again: one validator per 1.1 kB.

**How it differs from "construction A with a sampled roster".** There, a roster member must be online at release, so the threshold must sit below the honest fraction and the roster needs hundreds of members. Here a maker is not needed at release at all. Liveness comes from the global quorum; privacy comes from the sample. That decoupling is what allows near-unanimity among 28.

**The open point: a maker that shares a seed which does not regenerate its posted key.**
- It is always caught at release and is self-proving evidence. But the ciphertexts that used the key are lost.
- Cut-and-choose (deal two, open one) catches half. If a third of makers cheat at once, most ciphertexts lose more than two keys [RAN: log₂ of the loss probability is −0.2 at k = 28, k′ = 26]. So cut-and-choose gives eventual liveness after the cheaters are burned, not per-ciphertext liveness.
- A proof of correct key generation per key (a hash-based proof over the SHAKE-based key generation, batched per maker) gives per-ciphertext liveness. I did not size it.
- Sharing (s, e) linearly and checking t̂ = Â·ŝ + ê on shares proves the linear relation but not shortness, and q = 3329 has no room for a shortness proof with slack.
- At degree 2f the acknowledgement quorum has the zero-redundancy problem of L12; Route F's fingerprints apply.

**Where it sits.** Between A (linear ciphertext, no dealing, threshold exact) and B (1.1 kB, MPC per key, privacy f). It is the only option here that is FIPS 203 for the sender, needs no MPC, has a storage threshold up to 2f+1, and has ciphertexts independent of n.

### 8.4 Any-trust shuffles for sealed cells

[INFERRED.] The root's condition for taking a dishonest-majority protocol with abort is that a retry must not let the adversary choose among outputs it has seen.
- For a shuffle of *sealed* cells the output is a list of ciphertexts. Seeing it tells the last hop nothing about content, so its decision to abort cannot depend on content.
- A re-run with a different chain shows a second, independent permutation of the same multiset. Two independent uniform permutations of one multiset link nothing, provided each run has an honest hop.
- So abort, identify, exclude, retry is sound here in a way it is not for, say, a beacon.
- What remains is identification. A stall is visible under synchrony. A hop that substitutes items is the tier-1 problem of L24; it needs per-hop accountability (trap items or partial checking), which neither L24 nor I read.
- Under B-style sealing a withheld batch is opened by the slot key anyway. So the chain must run on secret-shared or still-masked cells, or with tickets, exactly as L24 concluded for its relay tier.

---

## 9. Privacy beyond n/3: where each cap comes from, and who can take the trade

| Primitive | Cap today | Where the cap comes from | Dishonest-majority version | Cost | What blocks it |
|---|---|---|---|---|---|
| Threshold ML-KEM generation | f | multiplying two shared values: products of degree-D sharings need 2D < n even with abort, and D ≤ f with guaranteed output. Not privacy | additive protocol among 2f+1, or among a sampled any-trust set, with silent pairwise OLE (§5) | about 41 kB per member per key online; pairwise seeds | dealer-free malicious seed generation over F_3329; small-field MACs; identifiable abort (open the failed batch). Abort after the public key is seen biases the key, does not leak it |
| Storage and release of a slot key | f with error correction; 2f with detection | Reed–Solomon decoding of degree d against f errors needs d + 2f < n | none needed; it is linear | L12 Route F: 60–120 B per validator per key | nothing; L12 has it |
| Anonymity shuffle | n/3 (switching network), n/4 (Blinder) | robust reconstruction of a degree-2t product | any-trust chain or mixnet: privacy against all but one hop (§8.4) | k sequential hops, linear work | per-hop accountability without discrete log; latency of k hops |
| Private reads | 33 of 100 | L24 chose the coded Shamir setting for robustness and scan size. Uncoded, t can rise to 66 with 67 answers and no error tolerance | single-server lattice PIR is private against every coalition and is already L24's choice for results | as in L24 §3.2 | selective failure when one server can make one client fail; this is why L24 kept the threshold version for keys |
| C1 key and perturbation dealing | 2f in v1, f in v2 | nothing in privacy: dealing and release are linear, and v1 ran at t = 2f+1. v2 lowered it to buy robust decoding | stay at 2f+1 with detection and attribution instead of correction | Route F-style fingerprints, or a lattice proof per share | kernel-preserving bad shares (pqtr `IDEAS.md` carbon-c1 §6); forks at t = 2f+1, which slot-bound identities or §8.1 address |
| Dealt slot keys (§8.3) | 2f for storage, any-trust for makers | — | it is already the trade | 30–77 kB ciphertext | verifiable dealing |

Two general points [INFERRED].
- In every row the n/3 or n/4 figure is the price of *correcting* errors or of *multiplying* shares. None is a privacy limit.
- The trade is clean exactly where the computation has no private inputs or produces only sealed outputs: key generation, dealing, shuffling sealed cells. It is not clean where a failed run reveals something chosen by a user, which is the selective-failure pattern in reads and in admission.

---

## 10. What I read and what I did not

**Read in this lane** (lines of the extracted text).
- Lane reports: L24 about 560 of 577, plus lane W notes about 330 of 881; L14 469 of 469; L17 175 of 372; L25 about 250 of 406; L22 about 130 of 514; L20 11 of 322; L19 62 of 263; L12 58 of 391.
- pqtr: `reports/pqtr-a.md` 101 of 324; `IDEAS.md` 70 of 70; `c1/definitions_and_games.md` 147 of 147; `c1/parameters.md` about 45 of 54, the table rows.
- ember's notes: `rss-pcg.md` 129 of 129; `hss-ram.md` about 155 of 445; `dark_fba.rs` 60 of 4,906 (an auction, not an anonymity layer; nothing used).
- Papers: 2024/1113 about 340 of 1,916; 2024/467 260 of 2,449; 2025/436 30 of 2,598; 2023/845 about 40 of 3,211; 2026/1948 about 95 of 4,643; 2026/1826 92 of 4,466; 2025/1384 45 of 1,875; arXiv 1002.4561 about 80 of 923; arXiv 2002.02516 about 60 of 4,044.

**Not read.**
- pqtr `mpc-design-alternatives.md`, `reports/pqtr-mpc-fix.md` and L21: packing, dropped.
- Ringtail's appendix proof; MuSig-L; the two-round scheme from algebraic one-more MLWE (2024/496).
- Any mixnet paper: cMix, Atom, Riffle, randomised partial checking, Trellis. Everything said about them is from memory.
- HSW25 beyond its abstract; 2026/1826 beyond §4.3.
- eprint 2023/845 beyond the introduction; 2025/1223; 2026/196; 2022/712. The 2 MB per seed pair in `model.py` §4 is a guess.
- Communication-locality papers and the 2023/1773 any-trust DKG: titles and snippets.
- mmCipher itself; I rely on L17's reading.

**Not done.**
- No cryptanalysis of D2, no lattice estimator run, no linear-programming run for the rounding variant in §2.
- No builds. All numbers are Python arithmetic. Constants marked GUESS in `model.py` have no source: XOR throughput, share size in §8.3, seed-pair cost, the 300 B body.
- The recursion model of X5 was not built; §4 explains why.
- No proof of anything. §8.1 is a transposition of a published proof to a different scheme, and the transposition is unchecked.

---

## Files

- This report: `<scratch>`
- Scripts and outputs: `<scratch>`, `<scratch>`, `<scratch>`, `<scratch>`
- Extracted paper texts: `<scratch>`
- Search results and arXiv downloads: `<scratch>`
- Added to `~/paperbin`: `2010-king-saia-scalable-byzantine-agreement-adaptive-adversary-1002.4561.pdf` and `.txt`; `2020-boyle-cohen-goel-byzantine-agreement-polylog-bits-per-party-2002.02516.pdf` and `.txt`.
- `WANTED.md`: nothing added; every eprint paper I needed was in the mirror.
