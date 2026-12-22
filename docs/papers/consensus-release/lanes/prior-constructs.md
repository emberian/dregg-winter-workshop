# Pre-2026 constructions we depend on: follow-ups, and what combining them gives

21 December 2026. Research lane for ember. Read-only on every repository.

**How this was made.** I read the pqtr reports and design notes, the lane reports named in the brief (verdict sections of all; L12, L22 §3–5 and negatives-revisited §6 and §8 closely), and the pqois prior-art report. Five sub-lanes searched for follow-ups, each with its own notes file:

| Lane | Scope | Notes |
|---|---|---|
| K | ML-KEM and Fujisaki–Okamoto, multi-recipient KEMs, GGM, commitments | `<scratch>` |
| M | square-root bits, honest-majority MPC, Reed–Solomon decoding, correlation generators | `<scratch>` |
| L | V3S and projection proofs, Hint-MLWE, trapdoors and threshold signing | `<scratch>` |
| C | lock rules, accountability, hash-based votes, baselines | `<scratch>` |
| P | anonymity and retrieval, hidden committees, route M, auctions | `<scratch>` |

Tags: [READ] with lines read of total where a lane gave them; [CATALOG] title and abstract in the local ePrint catalog only; [SEARCH] a search snippet only; [RAN] a script was run; [INFERRED] reasoning; [MEMORY] recall, unchecked. A statement credited to a lane carries that lane's tag, and I did not re-read its source unless I say so. The lanes used 37 Kagi searches in total; I used none.

Order of sections: findings that affect a claim (§1), inventory with verdicts (§2), improvement ideas (§3, the main part, as ember's clarification asked), per-construction detail (§4), what was not read (§5).

## 1. Findings that break or weaken a claim of ours

No published attack breaks a secrecy claim of A, threshold ML-KEM, TSKE or C1. One of our own mechanisms has an attack, one parameter margin is gone, and several statements need rewording. In order of weight:

**1.1 Route M accepts a mauled copy of an honest order, which isolates that order.** Found by lane P; I confirmed it by reading the code, and nobody has run it against the Rust.
- Our sentences: `pqtr/docs/reports/pqtr-a-2.md` §4, "A batch reveals only Σx" and "Duplicate orders are refused".
- Code [READ `pqtr/crates/pqtr-sched/src/linear.rs`, lines 360–472 of about 720]: the pad is SHAKE(label, ss, digest, j) with `digest = sha3_256(prefix)`, and the prefix is the header and context only. It does not cover y or the wraps. `batch` refuses a repeated hash of the *whole* order.
- Attack: copy every wrap of an honest order and attach a different y′. The hash differs, so the order is admitted, and every member adds the same mask share twice. The batch result then contains 2x of the victim. With B copies among B honest 0/1 orders the victim's vector is read off exactly. No censorship of other orders is needed. This is stronger than the "adversarial filler" caveat the report already states.
- Lane P ran it on an arithmetic model [RAN `P/scripts/copy_attack.py`] and notes the same gap was found in Willow's proof (eprint 2026/264).
- Fix, two parts: refuse a batch in which any (member, KEM ciphertext) pair repeats, and bind the pad to y and all KEM ciphertexts. Binding alone is not enough: a copy that changes one member's padded bytes is corrected away by Berlekamp–Welch [INFERRED, mine].

**1.2 C1 v2's correctness margin is gone.** Found by lane L [RAN `L/scripts/c1_slack.py`]. I re-did the slack arithmetic from its stated inputs (acceptance bound 5,829·σ, α = 33.9, hence 15.6) and it agrees; I did not recompute the noise total.
- Our sentence: `pqtr/docs/c1/v2/params.md` §5 item 2, "we kept v1's γ = 8 as a conservative value", and the §3 row "margin +1.27 bits".
- With the code's acceptance bound and mask width (`pqtr-c1/src/v3s.rs`), the published masked lemma (Jeudy–Sanders, eprint 2026/1920, Lemma 4.1) proves a slack of 15.6. Worst-case dealing noise is then 2^58.69, and 2^59.00 with the bit-drop terms, against q/4 = 2^59.
- Consequence: f dealers who pass V3S could make honest ciphertexts fail to decrypt. This is liveness, not secrecy.
- Repairs: a narrower mask, one more bit of q, lane L's hypothesis H1, or the levers of §3.5 (worth about 1.3 bits).

**1.3 Both V3S users apply the projection lemma outside its stated modulus range, and "2⁻¹²⁸ per challenge" is a heuristic.** Lane L.
- TSKE says so (§7 item 1). C1 does not: its proven bound is 2^49.5 where ENP24 Lemma 2 needs at most 2^42.6 at q = 2^61 [RAN].
- ENP24's own remedy is a larger dealing modulus q_V3S, a multiple of q, with shares reduced mod q afterwards [READ 2024/959, lines 1777–1780 of 4,056]. Neither crate uses it.
- The source lemma (LNP22 Lemma 2.9) rests on a Gaussian substitution; for a 1-sparse vector the intermediate claim is false (exact value 2⁻²³⁷·² against a claimed 2⁻²⁵⁶) [RAN], though the conclusion is not refuted. LEASH (eprint 2026/2898) reports the same kind of defect in LaBRADOR's lemma and gives a rigorous dimension-free statement (Theorem 4.2: 1,024 rows, 250u ≤ q).

**1.4 The two-layer release and the "share on the commit vote" rule are published and uncited.** Lane C.
- Boneh, Bünz, Nayak, Rotem, Shoup, eprint 2025/279, Fig. 1 and §7.1 [READ, lines 927–1075 and 1366–1446 of 2,024, February 2025 mirror copy].
- Affected: L19 §2.1 "Two-layer variant … [INFERRED, not built]" and L19 §0 item 1, which credits only Xiang et al.
- In the other direction, that paper says its framework applies to Tendermint with the block as context. L19's six-round execution and the Isabelle `round_free_binding_exposes_all` contradict that as written [INFERRED from the reads]. A later revision exists and is unread (on WANTED.md). "Decryption-as-Vote" (ICICS 2026) is unread.

**1.5 "A second witness has probability < 2⁻⁵⁴²³" is not proved.** Lane K.
- Used in `pqtr-mpc-fix.md` §1, L12 §3.1 and §5 (S6), and IDEAS item 1.
- The count assumes Â·Δŝ is uniform for every nonzero difference, which fails when Δŝ vanishes at NTT slots. A union bound with the trivial count for those gives only 2⁻²⁵ [RAN `K/calc.py`]. The conclusion very likely stands; the number needs a count of short elements in the slot ideals (Stehlé, eprint 2026/3104, Lemma 7 is the machinery).

**1.6 Statements to reword, no change to code.**
- *Agreement in construction A* (`pqtr-a.md` §2, "δ ≈ 2⁻¹⁶⁴ per wrap, and the sender would have to grind K"): against a quantum sender who holds a member key the term is about 8(q+1)²·δ (HKSU 2018/928 Lemma 2.9), which stops being small near 2⁸¹ evaluations. It affects only "some openers get `Inconsistent`". [lane K]
- *L24* line 318, "No coalition of 33 validators learns anything about the permutation": the joint shuffle it builds on says of itself that its permutations are "biased … nearly uniform" [READ AsynchroMix 2019/883 by lane P].
- *L25* line 162, "At privacy f it only detects": detection-only lets f validators exclude chosen honest orders and learn a chosen-subset sum (eprint 2026/2074), and a client-supplied fully linear proof avoids it. [lane P]
- *L12 §1.3*, "block h+1 cannot commit without 2f+1 valid shares": CometBFT lets late precommits enter the extended commit without `VerifyVoteExtension` [READ spec by lane C]. The combiner must verify again. `pqtr-mpc/src/bft.rs` already does.
- *L12 §3.4*, "a ceiling at 1.33 f": that is the Johnson radius, not a limit (§3.1). *L12 §3.1*, "for adversarial ones I have no bound": a bound exists (§3.1). [lane M]
- *"valid FIPS 203 decapsulation key"* (`pqtr-mpc-fix.md` §1): FIPS 203 §3.3 and SP 800-227 require approved randomness for generation. Say "format-valid". [lane K]
- *GGM* (`pqtr-a-2.md` §3): the hybrid over 232 levels gives selective security only; the adaptive statement is Cheng–Jaeger 2025/2122 Thm 5. [lane K]
- *pqtr-mpc-fix §1 step 2* says squares are masked by dealt degree-2f sharings. The code masks them with pairwise SHAKE streams over a rotating basis (`lib.rs:125–126`), so that hiding is computational. A key has 6,144 bits, not 6,400. [lane M]
- *carbon-tmlkem §5*, "already uses the revised 2019/1300 ePrint text": the mirror copy is the uncorrected February 2020 PDF. Harmless: see §4.3.
- *C1 params §5 item 1*: there is no factor-d discrepancy with 2026/021; the mirror version has an erratum (its Table 1 is gate count, not Core-SVP). [lane L]

**1.7 A gap in a harness.** `pqtr-mpc/src/bft.rs` keeps the one-time signature leaf counter in memory (`next_leaf: 0`, line 181; lines confirmed by my grep). A restart reuses leaf 0 on a different message. [lane C]

## 2. Inventory, ranked by how much rests on each construction

"Where" gives the main place only. Verdicts: **keep**, **adopt** (a newer result replaces a statement or a parameter), **changed** (an attack or correction changes something of ours), **lane** (worth a dedicated lane).

| # | Construction (source) | What rests on it | Where | Verdict |
|---|---|---|---|---|
| 1 | FIPS 203 ML-KEM-768; Fujisaki–Okamoto with implicit rejection | every sealed byte of A and of threshold ML-KEM; the sender side of all designs | `pqtr-sched/src/{schedule,envelope}.rs`, `pqtr-mpc/src/release.rs`, `isabelle/coupling/MLKEM_Keys.thy` | keep; adopt three newer statements; reword three claims |
| 2 | Shamir sharing, Reed–Solomon decoding (Berlekamp–Welch/Massey, Guruswami–Sudan) | every threshold and every robustness claim | all crates; `isabelle/threshold_mlkem/Shamir.thy`, `Formula_Sharing.thy` | **adopt** list decoding with the key as tag (§3.1) |
| 3 | Tendermint/CometBFT lock rule; "tight threshold" (Xiang et al., arXiv 2407.12172) | when a share may be released | `bft.rs` in three crates; `isabelle/coupling/` | keep our rule; cite 2025/279; one caveat |
| 4 | Square-root random bits, exact CBD (Rotaru et al. 2019/1300; Bootland et al. 2025/699) | exact FIPS 203 keys from MPC | `pqtr-mpc/src/protocol.rs`; `Sqrt_Bits.thy` | keep; the 2026 correction does not reach us |
| 5 | Honest-majority MPC checks (Damgård–Nielsen extraction, 2018/570, 2019/646, 2020/134, 2022/831, 2022/1316) | soundness of key generation; blame | `pqtr-mpc` | keep; adopt recursive search for disputes; bit-slot dealing as an alternative (§3.2) |
| 6 | V3S and the projection norm proof (Espitau–Niot–Prest 2024/959; LNP22) | TSKE and C1 dealing, hence their moduli | `pqtr-tske/src/dkg.rs`, `pqtr-c1/src/v3s.rs` | **changed**: slack and modulus range (§1.2, §1.3); **lane** |
| 7 | Hint-MLWE (2023/623) and variants | C1's secrecy proof; TSKE's hint leakage | `docs/c1/v2/theorem.md` | keep; adopt the adaptive theorem (2026/1585) |
| 8 | Lattice trapdoors and threshold sampling (GPV; 2013/419; 2017/259; Mitaka 2021/1486; Plover; Ringtail 2024/1113) | C1 and its successors | `docs/c1/` | **lane**: exact sampling after Kettle (2026/2288) |
| 9 | GGM puncturable PRF | A's master key, branch sealing, erasure | `pqtr-sched/src/master.rs` | keep; adopt Cheng–Jaeger; salt the child hash |
| 10 | Hash commitments, Merkle trees, committing AEAD | evidence; body binding | `pqtr-core/src/{merkle,body}.rs` | keep |
| 11 | One-time hash signatures (WOTS, target-sum); ML-DSA-65 | vote authentication in harnesses and in pqois | `pqtr-mpc/src/bft.rs`, `pqtr-core/src/sig.rs` | adopt target-sum sizes; fix state (§1.7, §3.3) |
| 12 | Secure-aggregation pattern (route M) | linear function release | `pqtr-sched/src/linear.rs` | **changed** by the copy attack (§1.1); adopt fully linear input proofs |
| 13 | Multi-recipient KEMs (BBS03; 2020/1107; mmCipher 2025/1000) | the shared-randomness negative; compact mode | `pqtr-a.md` §3; L17 §1 | keep the negative "for this shape" |
| 14 | Joint shuffles, multi-server PIR, DPFs (AsynchroMix, Goldberg, Riposte, Blinder) | L24's anonymity design | L24 | **changed**: shuffle bias (§1.6); adopt SLIDE |
| 15 | Correlation generators from quasi-abelian syndrome decoding (2023/845) | the route to 2f-private generation | negatives-revisited §5; L25 §4 | keep; re-derive parameters after two small-field breaks |
| 16 | Demand types and product-mix auctions (Baldwin–Klemperer 2019) | which order classes clear | L18 | keep |
| 17 | Simplex and signature-free Simplex; Cordial Miners | pqois ordering; the COMMIT-carried share | `pqois/docs/prior-art/` | keep; one lemma could be derived once (§3.6) |
| 18 | BFT forensics (arXiv 2010.06785); slashable secrecy | evidence design | L3; `isabelle/Evidence.thy` | keep |
| 19 | Hidden committees (2025/1384) | the sublinear-ciphertext negative | L17 §3 | keep the negative |
| 20 | tlock, McFly, discreet log contracts, commit-chain swaps | baselines | L15, L16 | keep |

## 3. Improvement ideas from holding the foundations together (the centre of this report)

Everything in this section is [INFERRED] unless tagged. [RAN] means a script in `<scratch>` with its saved `.out`. Nothing here is proved or built. Each idea names the first check that could kill it.

### 3.0 Two abstractions that most of our constructions are instances of

**A1. Every release is a public linear functional of dealt sharings.** Validators hold shares of a space of secrets fixed at dealing time. An event names a public functional ℓ, each validator publishes ℓ applied to its shares, and the public reconstructs ℓ(secret).

| Construction | Functional ℓ | Known when | One-shot rule today |
|---|---|---|---|
| Threshold ML-KEM, TSKE | select key b | at dealing | none needed |
| Route M | sum over the batch | at batch close | one sum per tag |
| C1 | p + c0(id)·S | slot-bound: at dealing; content identity: after decision | one identity per pool |
| C1″ (nonce matrix) | p⁽⁰⁾ + P·u(id) + c0(id)·S | after decision | one identity per pool (see 3.4) |
| C3 comparison, Beaver openings | masked differences | at release | one per triple |
| Public-coin extraction | rows of M over n dealings | after the coin | none |

Three properties decide everything, and they are the same three in every row.
- *Privacy is a spectral condition on the functionals released so far, restricted to honest randomness.* It is a rank condition for uniform masks (Shamir, Vandermonde extraction, route M batches, the aggregate-on-a-grid leak of L18 §3.1). It is a Gram or smallest-singular-value condition for Gaussian masks (extraction's s_min(M_H) in L22 §3.2, the fork attack on C1, hint counting in the shared-randomness attack of pqtr-a §3). "One-time" is the degenerate case where a second functional already makes the matrix singular.
- *Robustness is decodability of the code that ℓ induces on the shares.* There are three ways to get it: unique decoding (degree ≤ f), a list plus a public validity tag (Route B, Route D, idea 3.1), or commit-then-fingerprint (Route F).
- *Verifiability depends on whether ℓ is known before dealing.* If it is, each validator's answer is a fixed value and a hash commits it (Route F, slot-bound C1). If it is not, a hash commitment cannot follow ℓ, and I show below why no compressing commitment can (3.1, "why Route F cannot be carried to C1").

Use: one "release ledger" type in pqtr that records, per dealt object, the functionals released on it and refuses a release that would violate the object's spectral condition. Puncturing, one-shot sums, pool states and the durable vote log become instances. In Isabelle it is one lemma family in place of four.

**A2. Every release is an adaptive key compromise, and nothing is decrypted before it.** Lane K found the matching published notion: simulation security under adaptive compromise (Jaeger, eprint 2024/727 Thms 4.1, 5.1, 5.2 for hashed KEM plus one-time pad; Cheng–Jaeger 2025/2122 Thm 5 for GGM trees with adaptive punctures and no path-length loss) [READ by lane K at theorem-statement level]. Construction A's wraps are exactly "hashed KEM plus pad", so late opening is covered in the programmable random-oracle model, and one proof can cover GGM seeds, wraps and late opening together.

The second half has three consequences that we have noticed separately and never used together:
1. *The right secrecy notion is non-malleability under one parallel opening,* which IND-CCA implies but which needs no decapsulation oracle. Implicit rejection and a hidden z have no job. Derived z = H(ek, ŝ) additionally gives the binding property that stock seeds lack [lane K, from Schmieg 2024/523 Prop. 2].
2. *A decryption failure leaks nothing; it is a public, attributable liveness event.* So the failure target δ is a liveness parameter (2⁻⁴⁰ to 2⁻⁶⁴), not 2⁻¹²⁸. TSKE §7 item 5 says this and then still sizes capacity with τ(2⁻¹²⁸) = 13.78. Ideas 3.2 and 3.5 spend it.
3. *Every proof challenge can be a chain coin fixed after the commitment,* with one attempt and a slashable failure. That is an interactive proof, so 40 to 64 bits of statistical soundness replace 128 bits of grindable Fiat–Shamir. Idea 3.5 quantifies it for the projection proof.

---

### 3.1 Robust release near 2f with no commitments, at every n: a list, and the public key as the tag

**Combination.** List decoding (two decoders below) + the validity relation our keys already satisfy (L9's KeyValid; for C1, F_id·z̄ = t with z̄ short) + packed sharing.

**The limit it removes.** Unique decoding stops at degree f (v2 spec §1: "f+1 is the largest robust threshold without per-share verification"). L12 has Guruswami–Sudan stop at 1.33 f, Route D reach 2f by lattice reduction for n ≤ 199 only, and Route F reach 2f with hashes but not for C1's key share. C1 v2 therefore sits at t = f+1, and the 2f design says of its key share "guaranteed by lattice reduction, not by a theorem" (open.md B2).

**Why Route F cannot be carried to C1 (new, short argument).** C1's release share is z_i = [p]_i + c0·[S]_i with c0 a ring element known after the decision. A fingerprint φ that is committed for [S]_i in advance and still checkable on c0·[S]_i must satisfy φ(c0·x) = c0·φ(x): it is an R_q-module map. Its kernel is an ideal, and R_q splits into NTT coordinates, so every such map is a selection of coordinates. A cheater who corrupts one unselected coordinate passes. No compressing, c0-equivariant fingerprint exists. What remains is a full-size ring MAC (designated verifier, n² tags), a linearly homomorphic lattice commitment (v2-2f "Option V", 115–245 kB per validator per pool), or no per-share verification at all, which is this idea.

**The principle.** With privacy above f, shares alone can never single out the true polynomial (L12 §2.1). But a decoder can return a small, structured set of candidates, and the public key selects among them. This is how robust secret sharing is built from list decoding and an authentication tag (Cheraghchi 2015/951; Cramer–Damgård–Döttling–Fehr–Spini 2015/1089) [CATALOG]. Our keys carry the tag for free. Route B and Route D are the two crude instances.

**Decoder (a): the sharing we already have. Found by lane M.** Our 768 (or 4,096) parallel sharings are an interleaved Reed–Solomon code. Guruswami–Xing (arXiv 1708.01070, Lemmas 7.1, 7.3, 7.4) [READ by lane M, lines 1395–1540 of 2,884]: for *any* pattern of e ≤ (s/(s+1))(n−k) wrong positions, the secret vector lies in a coset of dimension ≤ s−1, computable in O(n³).
- At stored degree 2f − c this gives a coset of dimension at most ⌊f/c⌋ for every adversarial error matrix [INFERRED by lane M and re-derived by me from the condition f < s·c]. L12 §3.1 says "for adversarial ones I have no bound".
- The key relation then picks the point. For an ML-KEM key the unknowns are a few coefficients in [−2, 2], so for small dimension this is plain enumeration and the whole decoder is a theorem: c = f/3 gives dimension ≤ 3 and 125 candidates; c = f/8 gives 5⁸ ≈ 390,000.
- For larger dimension it is Route D's lattice step, at a dimension that no longer grows with n. At n = 2000, c = 10 (threshold 1,323 of 2,000) the dimension is at most 66, the largest rank L12 solved with LLL.
- So Route D is not confined to n ≤ 199, the sharing does not change, and C1's z1 gets the same treatment.
- Lane M's toy check: GF(31), 72 of 72 runs including rank-1 and framing errors [RAN by lane M, `M/scripts/gx_check.py`]. Full size is not run.
- Lane M also found that L12's "ceiling at 1.33 f" is the Johnson radius and not a limit of the code: eprint 2026/2056 Thm 1.1 moves plain Reed–Solomon over GF(3329) to about 1.41 f, and arXiv 2609.08005 Cor. 5.1 reaches capacity for prime fields with impractical exponents [READ by lane M].

**Decoder (b): a folded sharing, when the secret is packed or the tag is not a lattice relation. Mine.** Decoder (a) needs the candidates to be searchable by shortness. It does not survive packing (L12 §3.1: "Packing defeats it"), and it does not help when the tag is "this seed regenerates that key" (A′) or a hash.

Give each validator a *bundle* of m evaluation points α_j, γα_j, …, γ^(m−1)α_j of one polynomial of degree < K that carries w secret coordinates at further points. Privacy is exact against c = ⌊(K − w)/m⌋ colluders. The Guruswami–Wang linear-algebraic decoder for folded Reed–Solomon codes [MEMORY: IEEE Trans. IT 2013; not re-read] returns an affine space of dimension ≤ s−1 containing every polynomial that agrees with n − f bundles; anchoring on one bundle at a time prunes it to an explicit short list; any tag selects. All blocks share the wrong bundles, so one random combination is decoded and the rest is erasure decoding.

Privacy that tolerates f wrong bundles, with w = m (share size unchanged) [RAN `folded_params.py`]:

| n (f) | unique | Guruswami–Sudan | m=32 | m=64 | m=128 | m=256 | 2f |
|---|---|---|---|---|---|---|---|
| 100 (33) | 33 | 44 | 52 | 55 | 58 | 60 | 66 |
| 400 (133) | 133 | 178 | 210 | 224 | 235 | 243 | 266 |
| 1000 (333) | 333 | 444 | 528 | 562 | 590 | 610 | 666 |
| 2000 (666) | 666 | 889 | 1057 | 1126 | 1181 | 1222 | 1332 |

**Packing that keeps robustness.** L9 §0 says packing at n = 3f+1 must be paid for in generation liveness, in privacy below f, or in a smaller corruption bound; L22 §3.3 has the unique-decoding law p + 2e + 2(w−1) ≤ n−1, which at e = f leaves nothing. With a list and a tag the law is roughly p + w/m ≤ 0.56 n to 0.6 n at e = f. For an ML-KEM-768 secret key, robust against f wrong shares, no commitments [RAN `folded_packing.py`]:

| n | m, w | privacy | release share | points |
|---|---|---|---|---|
| 100 | 24, 256 | 40 (1.21 f) | 72 elements, 108 B | fit GF(3329) |
| 100 | 64, 768 | 44 (1.33 f) | 64 elements | need GF(3329²) points |
| 2000 | 64, 768 | 1,115 (1.67 f) | 64 elements | need GF(3329²) points |
| 2000 | 32, 768 | 1,034 (1.55 f) | 32 elements | need GF(3329²) points |

Unpacked, the release share is 768 elements (1,152 B). An extension-field element is 3 B, so the last three rows are 192 B, 192 B and 96 B. This is the release half of pqtr-mpc-fix §5 item 1 ("Packing. This is the main cost lever"): a share 6 to 12 times smaller, privacy *above* f, and the padding-slot and framing problems of the old packed path do not arise because nothing is verified per share. The generation half (checked transforms into the folded layout) is unchanged work.

**Toy run** [RAN `folded_decode.py`: GF(3329), n = 61, f = 20, m = 32, privacy 31, where unique decoding gives 20 and Guruswami–Sudan 27]. Four adversarial patterns for the 20 wrong bundles, one seed each:

| Pattern | Free parameters (bound 4) | List |
|---|---|---|
| random garbage | 0 | the true polynomial |
| L12 §2.1 framing (second codeword, same secrets) | 1 | true, and the adversary's, same secrets |
| second codeword with different secrets | 1 | true, and the adversary's, different secrets (the key check removes it) |
| half garbage, half a shifted codeword | 1 | the true polynomial |

Interpolation took 68–74 s in numpy by dense elimination on a 1,708 × 1,712 system; structured solvers are quasi-linear [MEMORY].

**What it buys, by construction.**
- **C1:** from t = f+1 to 2f − c with decoder (a) and no change to the sharing, at any n. This replaces the lattice-only argument of v2-2f §7 with a bound on its dimension, and for an ML-KEM-shaped key with a theorem.
- **Threshold ML-KEM:** rung G1 (50 of 100) with no commitment layer; Route F stays for attribution and for exactly 2f.
- **Packed release:** decoder (b), table above.
- **A′ and other hash-tagged secrets:** decoder (b).
- Neither decoder gives attribution above f. Nothing can from shares alone.

**First checks that could kill it.**
1. Decoder (a) at full size: n = 2000, c = 10, f adversarial rows of rank 1, 66 and 666, then LLL. Lane M ran only GF(31).
2. Decoder (b): a written bound on the pruned list and a proof that anchoring finds every codeword in it. I recall list-size results of order 1/ε for folded codes from 2018–2025 [MEMORY; not read].
3. For C1: the secrecy proof with degree 2f − c in place of f, and whether z1's width makes the dimension-⌊f/c⌋ instance easy at the worst-case dealer width (v2-2f §7 needed BKZ there).
4. Decoder (b) for V3S dealings: the projection proof over a packed, bundled sharing (L22 §3.3: "V3S survives [INFERRED, not run]").

**Changes.** `docs/c1/v2/spec.md` §1 and `docs/c1/v2-2f/{design.md §7, open.md B2}`; `pqtr-c1/src/{shamir.rs,release.rs}`; L12 §3 table (Route B's ceiling, Route D's range, a new row); `pqtr-mpc/src/release.rs` and pqtr-mpc-fix §5 item 1 for packed release.

---

### 3.2 Bit-slot dealing: threshold ML-KEM keys at privacy 2f with no multiplications, stock FIPS 203 on the sender's side

**Combination.** Exact bits as the unit of key material (the threshold ML-KEM lane) + linear, dealer-only generation at degree 2f (TSKE) + fully linear proofs on secret-shared data, where the prover knows the witness and verifiers make only linear queries (Boneh–Boyle–Corrigan-Gibbs–Gilboa–Ishai 2019/188 [CATALOG; lane P read snippets only]) + a chain coin for slot assignment and bit flips + A2's relaxed failure target.

**The limit it removes.** We have two key-generation designs and each pays for what the other gets.
- pqtr-mpc is exact and FIPS 203-compatible, but a bit needs a product of two shared values, so privacy stops at f (below n/2 in any case, L12 §4.1). Any f+1 validators hold every key.
- pqtr-tske is linear, so privacy is 2f, but it proves shortness only approximately. The slack (6.87) and the worst case of f aligned contributions force q = 638977, a custom KEM, a lemma used outside its range (TSKE §7 item 1, and lane L finds the same for C1), and n ≤ 100.

The two are tied by one fact: *exactness needs a quadratic check, and a quadratic check among parties caps the degree.* That holds when the check multiplies shares of different parties. It does not hold when one dealer knows both factors: a dealer can prove b² = b for its own shared bits with a proof whose verification is linear in the shares, at any sharing degree.

**The construction.**
1. Every validator deals a pool of random bits, each Shamir-shared at degree 2f over GF(3329), with a hash commitment per receiver.
2. Each dealer proves that everything it dealt is a bit, with a fully linear proof over an extension field. After the chain coin, the dealer posts the few degree-2f answer polynomials, and each receiver checks its own point. The 2f+1 honest points determine a degree-2f polynomial, so a posted polynomial that no honest receiver disputes is the true one. A coalition of 2f already knows that polynomial from its own points and the public answer, which is the argument TSKE §2.2 uses for its w(Y).
3. After the dealings are fixed, the coin assigns S slots to every coefficient of s and e, from S distinct dealers, and one flip bit per slot. Coefficient = Σ (bit ⊕ flip) − S/2. Validators compute their shares locally. NTT and t̂ = Â∘ŝ + ê are linear.
4. t̂ is opened from shares at degree 2f (safe: L12 §2.3 V1) and each opened share is verified by Route F. No dealer's own contribution t_i is ever published. That matters: a dealer's contribution is sparse at known positions, and A·s_i + e_i would give exact equations on it. TSKE's "publish each t_i" does not carry over.
5. The sender runs stock ML-KEM-768 encapsulation. Release is TSKE's.

**What it buys.**

| | pqtr-mpc today | pqtr-tske today | bit-slot, S = 4 | bit-slot, S = 12 |
|---|---|---|---|---|
| Colluders who learn nothing from shares | f | 2f | 2f | 2f |
| Products of shared values | 6,144 per key | 0 | 0 | 0 |
| Sender | stock FIPS 203 | custom KEM, 2,808 B | stock FIPS 203, 1,088 B | stock FIPS 203, 1,088 B |
| Key distribution | exactly FIPS 203 | sum of n contributions | exactly FIPS 203 | bounded, variance 3 |
| Failure per ciphertext | 2⁻¹⁶⁵ | by capacity | 2⁻¹⁶⁵ | 2⁻⁵⁵·⁷ |
| Validators | any | ≤ 100 | any | any |
| Shortness proof | exact (squares) | approximate, slack 6.87 | exact | exact |
| Received per validator per key | 38.5 kB | n dealings × 5.8 kB | 9.2 kB | 27.6 kB |

Failure figures [RAN `bitslot.py`, the convolution method of the Kyber failure script; it reproduces 2⁻¹⁶⁵·² for FIPS 203 against the published 2⁻¹⁶⁴]: S = 6: 2⁻¹¹¹; S = 8: 2⁻⁸⁴; S = 10: 2⁻⁶⁷; S = 12: 2⁻⁵⁶; S = 16: 2⁻⁴¹. Traffic is 1,536·S shares of 1.5 B; at degree 2f two thirds of the receivers can derive their share from a pairwise seed (L22 §3.2 (b)), which divides it by about three; dealer-side packing of the bits of one key divides it again at a privacy cost of the packing width.

**The new kind of guarantee: degradation, not a cliff.** Colluding *share-holders* up to 2f learn nothing. Colluding *dealers* know their own bits, so a coalition faces the key with its own slots removed [RAN `bitslot.py`]:

| S | Coalition | Coefficients fully known | Mean variance of the rest (CBD₂ = 1.00) |
|---|---|---|---|
| 4 | f | 1.2% | 0.67 |
| 4 | 2f | 19.8% | 0.33 |
| 8 | f | 0.02% | 1.33 |
| 8 | 2f | 3.9% | 0.67 |
| 12 | f | 0.00% | 2.00 |
| 12 | 2f | 0.77% | 1.00 |
| 16 | 2f | 0.15% | 1.33 |

At S = 12 a coalition of 2f dealers faces a module-LWE instance whose secret and error have the variance of ML-KEM-768 itself, in 99.2% of the coordinates. pqtr-mpc gives such a coalition the key. The price is the failure rate 2⁻⁵⁶, which A2 says is a liveness number. S = 4 keeps the exact FIPS 203 distribution and trades it for a weaker residual.

**Why it should work.**
- CBD₂ is exactly a sum of four independent uniform bits minus 2, so S = 4 is exact; larger S is a wider centred binomial with every coefficient provably in [−S/2, S/2]. Slack is 1.
- The flip bits come after the commitments, so corrupt dealers cannot align their slots; that is the beacon-sign idea of TSKE §2.3, which fails there for whole contributions at f = 33 and works here because the unit is one slot.
- A wider key only makes the public key's own LWE instance harder. The ciphertext side is unchanged.

**First checks that could kill it.**
1. The lattice estimator on module-LWE (n = 768, q = 3329) with the residual mixtures above, with the fully known coordinates as perfect hints, for f and 2f at S ∈ {4, 8, 12}. My table is variance arithmetic only.
2. The fully linear proof for "all bits" at degree 2f against a dealer who also controls f verifiers: soundness field (GF(3329^k); k = 4 with a chain coin), zero knowledge of the opened answers, proof length (order √N elements in the cited paper [MEMORY]).
3. An audit of everything public about one honest dealer. I count hash commitments, masked fingerprint polynomials and the proof answers, and nothing else.
4. Packing and the slot layout: bits of one key only (L22 §3.3 shows why mixing keys in one polynomial leaks).

**Credit.** Lane P reached the first half independently ("fully linear proofs over validators' shares could replace TSKE's approximate norm proof and shrink q"). The slot assignment, the degradation table and the stock-encapsulation failure figures are mine.

**Changes.** `pqtr-tske`: `params.rs` (q = 3329, no capacity), `dkg.rs` (bit proof in place of the projection; slot assignment; no t_i), `kem.rs` (libcrux ML-KEM). The eight-phase skeleton, the fingerprints and `release.rs` stay. It would give L12 §4.2 a rung between G0 and G2 with no oblivious transfer.

---

### 3.3 One committed key tree for votes, releases and disputes

**Combination.** Construction A's seed release and `FraudProof` (a released seed either opens its wraps or is evidence) + the Fujisaki–Okamoto fact that a ciphertext under a released key is checkable by anyone + hash-based verifiable secret sharing with complaints + the dispute engine of pqtr-mpc + lane C's reading of eprint 2025/279.

**Observation.** Four of our sub-protocols have the same hole, a private message whose content cannot be shown to a third party, and four different workarounds:

| Where | Today |
|---|---|
| pqtr-mpc dispute | "Disputed pair (no blame)"; up to O(f²) re-runs (pqtr-mpc-fix §1 step 6, §5 item 3) |
| pqtr-tske dealing | a receiver "can prove nothing and says so; the dealer must open that receiver's shares on the board"; f receivers can force every honest dealer to open (§2.2, §7 item 8); withdrawal bias (§0) |
| Route M | "Verifiable sharing: a trader can deal an inconsistent sharing and spoil the batch" (pqtr-a-2 §4) |
| A′ dealer-sampled keys, resharing | post-quantum PVSS costed at 0.43 MB per dealing, because Kate et al. 2026/813 complain "by revealing an IBE key" (L12 §3.5) |

Construction A already contains the missing tool: a per-(member, tag) ML-KEM key from a committed GGM tree, whose seed the member can release. Add tag kinds `Channel(session, peer)` and `Ticket(lane, ticket)`.
- Every private message is an encapsulation to the receiver's one-time channel key plus a committing AEAD.
- A receiver who objects releases that leaf's seed (64 B). Anyone decapsulates and sees what was sent. The sender is blamed or cleared, with no judge and no response from the sender.
- What becomes public is traffic on one link in which one end is corrupt, so the adversary already had it.

**What it buys.**
- pqtr-mpc: a content dispute names a cheater at once; disputed pairs remain only for non-delivery.
- pqtr-tske: phases 3–4 lose the "dealer must open" branch and the griefing with it. With ciphertexts available before any t is opened, a withdrawn contribution can be rebuilt, which closes the residual bias of §0.
- Route M: each order carries a Merkle root over per-member (share, salt) leaves and one masked degree-test polynomial (the 2026/813 shape). A member whose ticket wrap fails releases that ticket's seed, and the order is excluded before sums are released. The trader stays offline. This is the "verifiable client sharing without public-key commitments" that lane P looked for and found only for replicated sharing (SCIF 2024/1821).
- Route P of L12: the IBE in 2026/813 becomes our key tree, with FIPS 203 only.
- Zero-latency release (lane C, H2): pairwise pads PRF(k_ij, round, digest) are a symmetric threshold IBE among validators. Running the 2025/279 compiler over them lets a locked vote carry the release for a key named (h, X), about 64·n B per vote, hash-only. The k_ij are these channel keys.
- One tree, one state file. The vote key, the release seed and the channel key for a view are leaves of one committed tree, and "write to disk before sending" covers all three. Lane C found that `pqtr-mpc/src/bft.rs` keeps the one-time signature counter in memory (`next_leaf: 0` at line 181; I confirmed the lines by grep); the same discipline fixes it.

**Abstraction.** A released seed with its Merkle path is a one-time signature on its tag. A quorum of releases is at once a decryption key and an outcome certificate. Construction A is witness encryption for hash-based quorum certificates over an enumerated message space; C1 is the same thing for an unbounded message space.

**First checks that could kill it.**
1. One key per (pair, epoch) or per session. A complaint opens the whole link for that key's lifetime; the argument that this is adversary-known has to be made for kept batches as well as discarded ones.
2. Availability: a "never received" dispute still needs the sender to post the ciphertext (not the plaintext).
3. Cost: n channel keys per validator per epoch at 1,184 B, fetched on demand; KEM-DEM per link.
4. Route M ticket keys must be single-use, or a released ticket seed opens other orders.

**Changes.** `pqtr-sched/src/{tag.rs,master.rs}` (two kinds), `pqtr-mpc/src/protocol.rs` (`resolve_dispute`), `pqtr-tske/src/dkg.rs` (phases 3–4), `pqtr-sched/src/linear.rs` (together with the fix for the copy attack in §1), `pqois` vote log.

---

### 3.4 Pools that degrade instead of breaking: the nonce matrix read as a Gram condition

**Combination.** Ringtail's nonce matrix as transposed in negatives-revisited §8.1 (C1″) + A1's spectral condition + the state discipline of one-time hash keys + the 2026 fault result lane L found (eprint 2026/2566 [CATALOG]: replaying one party's nonce in two sessions leaks that party's share).

**The limit.** A C1 pool is a one-time key in the strongest sense: two releases on one pool with different identities give S·(c0 − c0′) with no noise. A fork is one way to get that. A validator restored from a snapshot is another, needing no Byzantine behaviour at all, and f+1 such restores give the master key at t = f+1. C1-Fork2 was broken (L20 P1-4) and v2 dropped fork claims.

**Observation.** In C1″ a release is p⁽⁰⁾ + P·u_id + c0·S with u_id from a random oracle. Two identities on one pool give two different u, and the difference of the releases is P·(u − u′) + S·(c0 − c0′): the narrow matrix has become a mask as wide as the wide one. In a per-coefficient Gaussian model with the Ringtail row used in §8.1 (wide 2^37.3, narrow part 2^36.6) [RAN `forks.py`]:

| Identities released on one pool | Information about S, in units of one ordinary release (worst case) |
|---|---|
| 1 | 1.0 |
| 2 | 7.3 |
| 4 | 14.6 |
| 16 | 58.2 |

So a k-way fork, or k snapshot restores, costs about 3.6·k units of a release budget of 2³⁸ to 2⁴⁶, where C1 loses the key. With the narrow part twice as wide as the wide one the cost is about 1.25·k. negatives-revisited §8.1 asked "whether that is as good as C1-Fork2 needs checking"; this is the check in a scalar model, and it says the nonce matrix is better than Fork2 and makes pool reuse a budget event.

**What it buys.** C1″ already removes the second post-decision message. Read this way it also removes the fork caveat ("for content identities the loud threshold stays at f+1", open.md B1) and the snapshot hazard, with no extra dealing. The limit is k well below the number of columns (48): beyond it the u vectors become R-linearly dependent and the key falls.

**Generalisation, as a rule of design.** Make every one-time object few-time by deriving its use from a random-oracle combination of a small matrix of secrets. The same rule on the vote side is a few-time hash signature: lane C found CUTS (eprint 2026/2455: a 1,424 B key that keeps at least 128.6 bits after one reuse) [READ intro by lane C], which removes the "forgeable leaf" half of the restart hazard in pqois F §6.

**First checks that could kill it.**
1. The matrix-hint statement for k jointly Gaussian hints with covariance a·11ᵀ + b·UᵀU, with the ring structure in place of my scalar model (ENP24's MatrixHint-MLWE or 2026/1585 Thm 1).
2. Whether u_id for two identities can be made nearly parallel by grinding identities; the Gram matrix must be bounded below over adversarial pairs.
3. Lane L's caution (2026/1585, footnote on a flawed adaptive argument) applied to our Hyb5.

**Changes.** negatives-revisited §8.1 proof obligations gain one; `docs/c1/v2-2f/open.md` B1; `docs/c1/v2/spec.md` §7–8 pool states gain a durable log either way.

---

### 3.5 Three levers on projection-proved dealings that come from the chain, not from the lattice

**Combination.** A2's consequences 2 and 3 + the beacon signs TSKE §2.3 rejected + lane L's hypothesis H1 (a mask never helps the cheater).

**The limit.** Proven contribution norm = slack × honest norm. Capacity must hold f aligned contributions at a 2⁻¹²⁸ failure target. This sets q in TSKE (638977, and n ≤ 100) and takes modulus bits in C1. Lane L found that C1's slack is 15.6, not the assumed 8, which uses up its correctness margin (§1).

**The levers** [RAN `levers.py`; the model is the worst-case vector of the projection test, whose squared projection is a Binomial(rows, ½) multiple, as in TSKE §3]:
1. *Failure target 2⁻⁴⁰ in place of 2⁻¹²⁸* (failures are public and harmless): tail factor 13.4 → 7.5, a factor 1.8 of capacity.
2. *Chain coin for the projection matrix,* one attempt: at 256 rows the worst-case vector is guaranteed 72 nonzero rows at 2⁻⁴⁰ where a grindable challenge at 2⁻¹²⁸ guarantees 29, so the slack falls from 6.87 to 4.36. At 384 rows the tail factor goes from 1.68 to 1.25.
3. *Signs from the coin after commitment:* f aligned contributions become about 8.5·√f at 2⁻⁴¹. TSKE §2.3 is right that this does nothing at f = 33. It is decisive at large n.

| n | q needed today | With all three |
|---|---|---|
| 100 | 2^19.3 | 2^17.8 |
| 400 | 2^21.2 | 2^19.3 |
| 1000 | 2^22.6 | 2^20.0 |
| 2000 | 2^23.6 | 2^20.5 |

So TSKE with every validator dealing fits n = 2000 at about one more bit of modulus than it has now, where pqtr-tske §8 says "the parameter set does not admit it (209,185 against 10,867)". If lane L's H1 holds (slack halves again) the figures drop by one more bit.

For C1: levers 1 and 2 together are worth about 1.3 bits of noise margin (0.83 + 0.43 [INFERRED from the factors above; not recomputed in C1's noise formula]). That is the size of the margin lane L found missing.

**First checks that could kill it.**
1. Whether C1's and TSKE's correctness formulas use the tail factor where I assume.
2. The coin must be unpredictable when dealers commit, and an honest dealer's 1.2% retry (TSKE §2.2) must not give a second look at the coin.
3. Lever 1 changes what a malicious sender can do: it can grind its own ciphertext into a failure, which harms only itself, provided every opener reaches the same verdict (lane K's T1: opener-side decoding once keys are public).

**Changes.** `pqtr-tske/research/params.py` and `params.rs`; `docs/c1/v2/params.md` §3–5; bit-slot dealing (3.2) makes all of this unnecessary for the ML-KEM-shaped key, so these levers matter most for C1.

---

### 3.6 Smaller combinations, one paragraph each

- **Exact sampling for C1 on the engine we already have** (lane L, H2). Kettle (eprint 2026/2288) is threshold HAWK with an exact Gaussian: all products in preprocessing, two online openings of 1.9 kB, no flooding and no signing budget [READ by lane L, lines 170–300 of 1,434]. That is L22 §5.3 (b) realised by someone else, and pqtr-mpc has its ingredients (bits, sums of bits, batched checks, Reed–Solomon opening). For slot-bound identities both openings can be preprocessed. Obstacles: trusted key generation, HAWK's reduced security, and an IBE whose keys are such signatures exists only as feasibility. This is the route to a few-kB ciphertext and deserves its own lane.
- **Fully linear proofs for route M inputs** (lane P). A client-supplied proof keeps the validators' work linear, so input validity holds at privacy f *with* error correction, where L25 has "at privacy f it only detects". Whisper (2024/666) verifies all proofs of a batch with one field element per validator. With 3.3 this completes route M's "not provided" list except adversarial filler. It is the same tool as 3.2 with the trader as the prover.
- **Digit lanes for construction A** (lane C, H7). Register b keys per digit for d digits; the outcome's key is the set of its digit keys. 64 registered keys serve 65,536 outcomes at d wraps per member. One release per lane is already A's rule. In A1's terms the condition is that released digit sets form an antichain.
- **Locking from agreement, once** (lane C, H1). "f+1 honest locked votes make the slot univalent" follows from agreement plus one enabledness fact per protocol (an undecided honest party decides on any valid certificate). That would replace a per-protocol lemma in the Isabelle locale and give the Generic Simplex COMMIT lemma that pqois asks for.
- **Proportional response as an online clearing on route M** (lane P). For divisible goods it needs only a sum of bids per good per round, which is route M as built. It gives up commit-once.
## 4. Per construction: what we use, what changed, verdict

Kept short on purpose. The lanes' notes hold the theorem texts, line counts and the full follow-up lists.

**4.1 ML-KEM and Fujisaki–Okamoto** (lane K).
- (a) Seeds through `KeyGen_internal`; K-derived encapsulation coins with a whole-ciphertext re-encryption check (our own outer transform; no published proof of exactly this, nearest is PKEBC_FO over a multi-recipient PKE, eprint 2026/1428); derived z.
- (b) Late opening is no longer open in the classical programmable random-oracle model: Jaeger 2024/727 Thms 4.1, 5.1, 5.2 cover "hashed KEM plus pad" from one-wayness. In the QROM the nearest is Pan–Zeng 2023/1682 Thm 6.1, which leaves Kyber open. Best QROM bound: 2026/2370 Thm 17, with no square-root loss. δ = 2⁻¹⁶³·⁸⁶ is now proved (Stehlé 2026/3104, Lean 4). Binding: Schmieg 2024/523 recommends seed-as-key for protocols that reveal keys, which is what A does. Cryptanalysis: nothing moves Kyber-768 (2025/1904; 2026/279 costs about one bit).
- (c) A2 of §3.0; opener-side decoding after release (lane K, T1).
- (d) Keep. Adopt the three statements above. Reword per §1.5 and §1.6.

**4.2 Shamir and Reed–Solomon** (lane M).
- (a) Unique decoding at radius f for degree f; Guruswami–Sudan in Route B; LLL in Route D.
- (b) Guruswami–Xing arXiv 1708.01070 gives the adversarial bound Route D lacked; 2026/2056 and arXiv 2609.08005 move plain Reed–Solomon past the Johnson radius; Roth–Vontobel and arXiv 2504.10399 give the sharp unique-decoding trade-offs. No dealer-free robust sharing cheaper than Route F turned up.
- (c) §3.1.
- (d) Adopt.

**4.3 Square-root bits and exact CBD** (lane M).
- (a) Rotaru et al. Fig. 4 (GenBit): square, open, restart on zero, root in [0, p/2). One field, no subset sums.
- (b) The 2026 Journal of Cryptology correction (39:22; read by lane M through Springer open access, except lines 470–745) changes only the multi-modulus protocol Π_RandomBits, which opened unmasked integer subset sums of secret bits under an assumption the correction now calls insecure. GenBit is unchanged figure for figure. We do not inherit the flaw. Nothing published gives more than one bit per multiplication, and no exact dealer-free ML-KEM generation has appeared. L9 misses the threshold ML-DSA line (2025/1163, 2026/3044, 2026/3023) [CATALOG].
- (c) §3.2 replaces the squaring by a dealer's proof; lane M's hypothesis: a programmable generator gives (x, x²) natively, about 9.2 kB against the 41 kB of negatives-revisited §5.
- (d) Keep. Correct the two documentation points in §1.6.

**4.4 Honest-majority MPC checks** (lane M).
- (a) Vandermonde extraction; three blinded openings per session; dispute by replay.
- (b) Eprint 2026/475: a "robust recursive search" localises a failed check in O(n² log m) elements, against our full seed dump. Eprint 2025/1555: constant-overhead packing with guaranteed output at n = 3t+1 needs pairwise MACs and Θ(n⁷) batches, which supports L9's "packing is not free". No result gives privacy above n/2 without oblivious transfer.
- (c) §3.2 (no multiplications), §3.3 (blame without replay), §3.1 (packed release).
- (d) Keep; adopt the recursive search when the dispute payload matters.

**4.5 V3S and the projection proof** (lane L).
- (a) ENP24 Alg. 2 with Lemma 2; TSKE 256 rows, C1 384 rows.
- (b) Three statements of the lemma, with their modulus conditions, are tabled in `L/notes.md` §2: Jeudy–Sanders 2026/1920 (masked, heuristic), LaBRADOR 2022/1341 Lemma 4.2 (dimension-free, constants off by about a bit), LEASH 2026/2898 Thm 4.2 (rigorous, 1,024 rows). TSKE's three-case sketch in §7 item 1 is LaBRADOR's proof with its Berry–Esseen case missing.
- (c) §3.5; lane L's H1 (a mask never helps the cheater: slack 6.87 → 3.43, 15.6 → 7.8; checked numerically on 4,000 cases); §3.2 removes the proof for ML-KEM-shaped keys.
- (d) Changed. Worth a lane: one corrected lemma, one parameter rerun for both crates.

**4.6 Hint-MLWE** (lane L).
- (b) Adaptive hints: 2026/1585 Thm 1, with a footnote on a flawed adaptive argument elsewhere, a reason to re-read our Hyb5. Non-Gaussian secrets: 2025/1472, search version only. Ring-structured hints beat the uniform model (2026/2654) [CATALOG]. No attack on Plover-, 2026/021- or Ringtail-style masking.
- (d) Keep; adopt the adaptive theorem for C1″ and for extraction dealing.

**4.7 Trapdoors and threshold sampling** (lane L).
- (b) A threshold signature is an identity key only if it is hash-and-sign; every low-round 2025–2026 scheme except Pelican and Kettle is Fiat–Shamir. Smallest one-message signing with identifiable abort: Hermine 2026/419 (73 kB per party, N ≤ 64). Kettle 2026/2288: exact-Gaussian threshold HAWK, two online openings of 1.9 kB, no flooding. 2026/021's mirror version adds a robust variant for N ≤ 32. 2026/2566: nonce replay after state rollback leaks a party's share, which is our pool-reuse hazard (§3.4).
- (d) Lane: exact sampling on our MPC engine (§3.6).

**4.8 GGM** (lane K). Cheng–Jaeger 2025/2122 Thm 5: adaptive compromise, no path-length loss, ticket subtrees covered. Eprint 2024/275: an unsalted child hash loses log₂(total nodes) bits; put member and depth into `child`. Correlated trees are unsafe for us (2026/615) [CATALOG]. Keep.

**4.9 Lock rules** (lane C).
- (b) Kudzu, Hydrangea, Minimmit, Hamster (2026/1214) and Fast Tendermint read in pseudocode. One sentence covers every case: the share is safe exactly on the vote whose quorum is the decision certificate, bound to that certificate's statement, at that quorum. ArXiv 2610.16442 shows the first Fast Tendermint specification violated agreement with one Byzantine validator; with vote-carried shares that would be a confidentiality break.
- (d) Keep our rule (release after decision in code; locked-vote rule in L19 and Isabelle only). Cite 2025/279.

**4.10 Hash-based votes** (lane C). Target-sum at Alpenglow's parameters would cut our harness vote from 2,144 B to 952 B. CUTS (2026/2455) survives one reuse. Lower bounds 2026/2237 and 2026/3224 [CATALOG]: no much smaller hash-only vote, no compact threshold hash vote. Construction A's `Release` is already a one-time signature on the tag.

**4.11 Route M and aggregation** (lane P). Whisper (2024/666): one field element per validator per batch verifies all client proofs. SCIF (2024/1821): hash-based, t < n/3, guaranteed input inclusion, replicated sharing only. A barrier: robust additive randomized encodings are equivalent to obfuscation (2026/1937), so price-only clearing from one linear release needs preprocessing. Changed by §1.1.

**4.12 Multi-recipient KEMs** (lane K). Nothing newer makes a FIPS 203-compatible compression possible. "Real bound at q = 3329" is our own argument, not a theorem. For the compact mode: a hashed pad on mmCipher's KEM variant would avoid its doubling compiler (lane K, T2).

**4.13 Shuffles, PIR, DPFs** (lane P). SLIDE (arXiv 2608.27129): a uniform Shamir shuffle with guaranteed output at t < n/2, benchmarks semi-honest only. Eprint 2025/1067: onion routing anonymous against active corruption from CCA encryption alone, with abort. Multi-party DPF still needs all-party reconstruction (2026/1942). L24's selective-abort claim survives 2025/683.

**4.14 Correlation generators** (lane M). 2025/892 and 2026/1126 break small-field parameter sets (F₃, F₄, F₈); the bias shrinks as q grows. At q = 3329 parameters still need re-deriving.

**4.15 Demand types and auctions** (lane P). Baldwin–Klemperer Thm 4.3 is untouched (one expository sentence corrected by Jagadeesan–Teytelboym, REStud 2025). Arctic auctions are now strongly polynomial (arXiv 2609.36346). Nguyen–Vohra (JPE 2024) bound excess demand by 2(Δ−1) per good, a theorem for L18's open problem 5 [SEARCH]. Nothing makes indivisible commit-once clearing low-degree.

**4.16 Accountability, hidden committees, baselines** (lanes C, P). "Accountable Liveness" (2025/693): share withholding cannot be proved under plain partial synchrony [CATALOG]. Threshold traitor tracing has a lattice scheme with public tracing (2026/1965) and an Ω(t) ciphertext bound (2026/1523) [CATALOG]. HSW25's post-quantum overhead is about 430 kB, so construction A is smaller below about n = 384. drand still states that no post-quantum replacement exists [SEARCH]. No baseline row changes.

## 5. What was not read, and other limits

- Proofs of nearly every cited theorem. The lanes read statements.
- Most 2026 papers are known from the catalog abstract only; each lane's notes list them.
- Folded Reed–Solomon decoding and its list-size bounds are from my memory. I did not open a source. The toy run tests the mechanism, not the bounds.
- The fully linear proof paper (2019/188) was not opened by anyone here.
- No lattice estimator was run for any figure in §3.2 or §3.5.
- My scripts use simple models: per-coefficient Gaussians in `forks.py`, the worst-case-vector model of the projection test in `levers.py`, exact convolution in `bitslot.py`.
- I read `linear.rs` lines 360–472 for §1.1 and nothing else of the Rust; no Rust or Lean was built or run.
- Of the lane reports I read the verdict sections, and L12 lines 72–300, L22 §3.2–3.3 and §5.3, negatives-revisited §6 and §8 in full. I did not read L20, L21 or the transcript audit, nor the Isabelle theories themselves.
- Paperbin additions by the lanes: SP 800-227 (K); arXiv 2610.16442, 2608.13434, 2611.15847 (C); eight arXiv PDFs listed in `P/notes.md` §7. Lines appended to the shared WANTED.md: 2026/3113 (L), the revised 2019/1300 (M), the revised 2025/279 (C).
- Disk: the data volume is 98% full. Free space went from 169 to 165 GiB while the lanes ran. This lane and its sub-lanes wrote well under 100 MB, so something else is writing.

## Files

- Scripts and outputs for §3: `<scratch>` (`folded_params.py`, `folded_decode.py` and `.out`, `folded_packing.py` and `.out`, `bitslot.py` and `.out`, `levers.py` and `.out`, `forks.py` and `.out`).
- Catalog search used by all lanes: `<scratch>` over `<scratch>` (28,202 records, titles and abstracts).
- The brief the lanes shared: `<scratch>`.
