# L22: what would make C1 substantially better, and what lies beyond it

L22 lane, 21 December 2026. Research lane for the consensus-release paper. Nothing here is implemented in Rust and nothing is proved.

**Tags.** [READ source, place] = I read it there. [RAN script] = I ran it; scripts and saved outputs are in `scripts/` next to this file (run with `python3 -I`). [INFERRED] = my own reasoning or arithmetic. Paper texts I extracted are in `txt/`.

**What "C1" means here.** Three objects exist, and they differ.
- **v1** is the Carbon lane's C1: `~/dev/pqtr/docs/c1/{definitions_and_games,proof_and_attacks,parameters}.md` and `crates/pqtr-c1`. Threshold t = 2f+1, module rank 8–10 over degree 256.
- **The L20 audit** (`../L20-c1-audit/audit.md`) appeared while I worked. It breaks several v1 claims. I read it in full and do not repeat its findings; I cite them as [L20 Px-y].
- **v2 "Profile R"** (`~/dev/pqtr/docs/c1/v2/{spec,params}.md`, untracked, written by the auditor) also appeared while I worked. It sets t = f+1, rank 1 over degree 4096, and sends ω and ζ only after the block is decided.

Every improvement below says which of v1 and v2 it applies to.

---

## 0. Verdict

1. **Ciphertext size has a floor of about 36–46 KiB in this family, and no parameter choice moves it much.** The ciphertext is three blocks of `d` coefficients, and the modulus is fixed by flooding, dealer slack and correctness. Halving the ciphertext needs a different key sampler (§5.3), not tuning. [RAN `params_model.py`, `profile_t.py`]
2. **v2's ciphertext (74 KB) is 1.6–1.8 times larger than it needs to be.** Degree 4096 leaves about 80 unused core-SVP bits. A 3-smooth cyclotomic degree (2304 or 2592) gives 37–46 KiB at 107–132 core-SVP bits on the ciphertext side. NTRU trapdoors over such rings are in the literature. [RAN; READ Mitaka 2021/1486 §1 and App. B.3]
3. **Dealing is where orders of magnitude are available.**
   - The reported per-validator dealing figures count each dealer's broadcast once instead of once per receiver. Counted per receiver, v1 as built costs 3.2–4.1 MiB per validator per pool at n = 100 and about 880 MiB at n = 2000, against the reported 1.4–2.0 MiB and 38 MiB. [RAN `dealing_costs.py`; READ `dkg.rs:716-724`, `c1_bench.rs:61-65`]
   - Three changes bring this to about 50–190 KiB per validator per pool at both sizes: one combined low-degree polynomial per proof, seed-derived shares, and public-coin extraction of many perturbations from one round of dealings. [RAN; INFERRED]
4. **The report's own scaling idea is unsound.** Packing perturbations of different pools into one sharing ("width-100 packing for Prep only") leaks the master key from two honest releases. Packing the coefficients of one pool works, but the long-term key must be shared in the same packed form. [RAN `packing_checks.py` (A), (B)]
5. **One post-decision message is available today for identities that are a function of the slot.** If the identity released on a pool is fixed before the pool is dealt, the syndrome w can be agreed at dealing time, and release is one message. The same change makes forks harmless at one perturbation per pool. Identities that contain the block digest keep two identity-dependent phases. [INFERRED §3.1]
6. **Theorem 2 is a barrier to one proof technique, as L20 says, but the barrier is wider than C1′.** It applies to every scheme of the same shape (one local release message that is linear in shares dealt before the identity is known), including an exact Gaussian sampler with no flooding. I state it in that generality in §4. It does not apply when the identity is known at dealing time. [INFERRED; READ BKP13 2013/419 §3]
7. **Beyond C1.** With t = f+1 (v2), one multiplication of two shared values is free: the product has degree 2f and 2f+1 honest validators reconstruct it. C1 never uses it. Spending it on rejection sampling or exact Gaussian sampling in preprocessing would remove the release budget and cut the ciphertext to roughly 14–18 KiB or 4–8 KiB. This is the direction I would pursue; it is a sketch (§5.3). [INFERRED; READ Mitaka Alg. 6; READ Beskar 2026/3023 abstract]

These seven points assume the repairs of the L20 audit are made (a robust master public key, a game that matches the protocol, release that survives f wrong shares). Those are prerequisites, not improvements, and v2 makes them.

**Cold question.** *"Name the single change that would most improve C1 for a real deployment at n = 100 and at n = 2000, and what it costs in security or assumptions."*

- **n = 100: bind the identity to the pool before the pool is dealt** (§3.1).
  - Gain: one message after decision, instead of two (v2) or one plus a 13.6–19.8 KB payload on the precommit (v1). One pool per height. Two finalized blocks at one height release the same share, so a fork leaks nothing with K = 1.
  - Cost: no new assumption, and the secrecy game is a special case of the general one. The cost is in function: the validators release only identities determined by the slot (height, round, or one pool per member of a small enumerated outcome set). Identities containing the block digest stay two-phase. The syndrome w is public earlier; it is uniform and enters no hint unless the pool is released.
- **n = 2000: generate perturbations by public-coin extraction from one round of dealings by all validators** (§3.2), instead of f+1 = 667 fresh dealings per pool.
  - Gain: 3 to 6 dealings per pool instead of 667. With the combined broadcast polynomial this is about 0.2–0.4 MiB per validator per pool, against about 880 MiB counted per receiver. The honest mask per pool also widens by a factor 10–17, worth 3–6 bits of modulus.
  - Cost: no new hardness assumption. It needs a public coin that is fixed after the dealings are committed and that dealers cannot bias by more than a few bits; dealers must be statically corrupted or erase what they dealt before the coin is known; the extraction matrix must not have all-odd rows (§3.2, parity leak); and Hyb_1's "one honest dealer" step is replaced by a Gaussian linear-image lemma that has to be written.
  - Extraction alone leaves release traffic at 25–50 MiB per validator per pool if every validator combines. Either one combiner posts the key, which checks itself against mpk (§3.6), or shares are packed (§3.3).

---

## 1. Baselines

| | v1 K8 | v1 K10 | v1 K10 n=2000 | v2 P-R4096 |
|---|---|---|---|---|
| threshold t | 67 | 67 | 1334 | 34 |
| ring | k=8, d=256 | k=10, d=256 | k=10, d=256 | k=1, d=4096 |
| log2 q | 53 | 61 | 62 | 61 |
| release budget Q | 2^46 | 2^46 | 2^38 | 2^40 |
| mpk | 61.5 KB | 118.5 KB | 121.7 KB | 31.3 KB |
| ciphertext header | 31.3 KB | 47.2 KB | 49.2 KB | 74.4 KB |
| ω | 13.6 KB, on the precommit | 19.5 KB | 19.8 KB | 31.2 KB, after decision |
| ζ compact / full | 27.1 / 40.7 KB | 39.0 / 58.6 KB | 39.7 / 59.5 KB | 62.5 / 93.7 KB |
| dealing per validator per pool, as reported | 1.38 MiB | 1.97 MiB | 38.4 MiB | 3.19 MB (shares only) |
| core-SVP, key / ciphertext | 102 / 100 | 119 / 108 | 116 / 107 | 223 / 207 |

Sources: [READ v1 `parameters.md` §3; `carbon-c1.md` §3.3; v2 `params.md` §3–4]. Core-SVP for v1 is [RAN `params_model.py` part 2]; it agrees with L20's independent figures (119.7, 102.2, 109.5, 100.7) [READ L20 §7]. Core-SVP for v2 is v2's own [READ v2 `params.md` §3]; my model gives 218 / 203.

"128-bit" for v1 holds only in the MATZOV gate-count model, and the script that produced those figures is not in the repository [L20 §7, P2]. I use core-SVP throughout and compare designs only against each other.

---

## 2. Where the bytes go

### 2.1 Ciphertext

The header is (u0, u1, u2, v). Per coefficient, at v1 K8 [READ `params.rs:173-181`]:

| block | multiplies | bits sent | share of header |
|---|---|---|---|
| u0 | z1 = p1 + S·c0, as large as the flooding mask | 53 (nothing can be dropped) | 43% |
| u1 | c0, at most 2^10 | 25 | 21% |
| u2 | z3 = p3, the identity-trapdoor perturbation | 43 | 35% |
| v | — | 256 coefficients × 11 bits | 1% |

So the header is about `d·log2 q·(1 + 0.5 + 0.8)` bits. Three things set it [INFERRED]:
- `d`, by the hardness of the two LWE instances at the given q;
- `log2 q`, by flooding (√Q), by the ratio of the total perturbation to its honest part, and by correctness at 2^-128;
- the u2 block, which exists only so that the reduction can equivocate with an identity trapdoor.

### 2.2 The modulus budget

The modulus is roughly the product of four factors [READ 2026/021 §7 Eq. 32, 38; v1 `parameters.md` §2; RAN]:

| factor | v1 K10 value | lever |
|---|---|---|
| honest flooding width, ∝ M·√(Q·d_hint) | ≈ 2^39.5 | Q: half a bit of q per bit of Q |
| total perturbation / honest part | (1 + 33·8)·√2.5 = 419, 8.7 bits | dealing design (§3.2), V3S slack |
| at n = 2000 | (1 + 666·8)·√2.5 = 8,425, 13 bits | same |
| decryption tail, σ_r·√(2d)·τ(2^-128) | ≈ 2^10 | κ; σ_r |
| strict-proof conventions (factor 2, σ0 ≥ 3.1) | ≈ 1.4 bits | proof technique |

My model reproduces the reported decryption noise of the four v1 presets to within 0.7–1.2 bits and, with that offset added, re-derives q = 57 / 62 / 63 bits against the as-built 56 / 61 / 62 [RAN `params_model.py` parts 1, 3]. It is a coarse model. It is good for comparing designs and not for freezing parameters.

### 2.3 Dealing, counted per receiver

A V3S proof broadcasts the projection polynomials: l polynomials of degree t−1 over Z_q [READ ENP24 2024/959 Alg. 1 lines 8–9, and §6.4: "It increases linearly with T as our V3S broadcasts an entire sharing"; READ `v3s.rs:22-24`]. Every validator has to receive every dealer's broadcast. The crate's byte count adds each broadcast once and the report divides the total by n [READ `dkg.rs:716-724`; `c1_bench.rs:61-65`; `carbon-c1.md` §3.3 "76.88 GiB cluster-wide (38.44 MiB/validator/slot)"]. My script reproduces the reported figures with that accounting and then recounts [RAN `dealing_costs.py`]:

| | reported (total / n) | received per validator per pool |
|---|---|---|
| n = 100, K8 | 1.38 MiB | 1.36 MiB shares + 1.88 MiB broadcast = 3.2 MiB |
| n = 100, K10 | 1.97 MiB | 1.95 + 2.16 = 4.1 MiB |
| n = 2000 | 38.4 MiB (39.4 by my arithmetic) | 38.9 MiB + 842.5 MiB = 881 MiB |

v2 raises l from 64 to 384 [READ v2 spec §0 #8]. If its proofs keep the same shape, the broadcast is about 6.6 MB per validator per height at n = 100, on top of the 3.19 MB of shares its table lists [INFERRED: 384 × 33 coefficients × 7.6 B × 2 proofs × 34 dealers].

---

## 3. Ranked improvements

| # | Change | Applies to | Expected gain | Cost | Risk | What must be proved |
|---|---|---|---|---|---|---|
| 1 | Identity bound to the pool before dealing (§3.1) | v1, v2 | One post-decision message. ω leaves the hot path. Fork-safe at K = 1. One pool per height | Only slot-determined identities get it | Low | Nothing new for secrecy. Robust agreement on w at dealing time |
| 2 | Extraction dealing + combined broadcast + seeded shares (§3.2) | v1, v2 | Dealing ÷ 10–60 at n = 100, ÷ 2,000–5,000 at n = 2000 (per receiver). 1–6 bits of q | A public coin; all validators deal each batch | Medium | Linear-image lemma; batched V3S soundness; coin-bias bound |
| 3 | Intra-pool packing over NTT coordinates (§3.3) | v1, v2 | Every per-validator message ÷ w. w = 12 at n = 100, 100–334 at n = 2000 | Privacy or robustness, on the line p + 2e + 2(w−1) ≤ n−1. DKG must share S packed | Medium | Packed V3S; simulation with zero masks; robustness under packing |
| 4 | Rank-1 ring of 3-smooth degree (§3.4) | v2 (and v1's module) | v2 sizes × 0.56–0.63. Against v1: mpk ÷ 4–7, DKG ÷ 7–10, sourced NTRU object | Trinomial ring arithmetic | Low | Parameter run with the lattice estimator; NTRU trapdoor quality at that degree (reduction only) |
| 5 | Modulus diet (§3.5) | v1, v2 | 4–9 bits of q; with #4, 36–42 KiB ciphertext | Rekey every 2^30 releases | Low | Tail bound replacing worst-case collinear dealers |
| 6 | One combiner posts the key (§3.6) | v1, v2 | Release traffic per validator O(1) instead of O(n) shares; ≈ 30 KiB on chain per identity | A combiner; nothing in trust | Low | KeyValid soundness is already what Dec checks |
| 7 | Choose the degree for robustness, with list decoding (§3.7) | v1 | f-robust release at privacy 44 (n = 100) or 889 (n = 2000) | Privacy below 2f | Medium | List-decoding bound with interleaving and KeyValid |
| 8 | Fork defence (§3.8) | v1 | Free with #1; otherwise K = 2 with a full-width shift | 2× dealing | High for K = 2: no proof [L20 P1-4] | A proof of K = 2 |
| 9 | Release budget and forward security (§3.9) | v1, v2 | Per-epoch keys with erasure give forward secrecy for unreleased identities | Epoch DKG; far-future senders need a long-lived key | Low | — |

### 3.1 Bind the identity to the pool: one message, and forks stop mattering

**Observation.** In v1 and v2 the Pre message exists because w_id = p0 + Â·p1 + H2(id)·p3 depends on the identity, and the identity is taken to be unknown until the proposal or the decision. If the identity for pool π is a public function of π, validators can exchange ω and agree on w_π when the pool is dealt. Rel is then the only message after the decision. The report records this as "TSKE" in one table row [READ `carbon-c1.md` §4]; I think it is the main deployment mode.

**Which identities qualify.**
- "Height h decided", the time-lock and encrypted-mempool case. A sender encrypts to any future height from mpk alone, with no fetch and no pre-generated slot key. drand's own documentation says no post-quantum replacement for its time-lock design is known [READ `search/s3.txt`, drand/tlock README: "There are also no quantum resistant scheme that we're aware of that could be used to replace our current design"].
- (h, outcome) for outcomes in a small enumerated set, with one pool per candidate. Unreleased candidates' pools are erased. Their w values were public, which is harmless: a pool that is never released contributes no hint [L20 §5; v1 proof Hyb_4, READ].
- Not (h, block digest). That identity exists only at the proposal.

**Why secrecy needs nothing new.** An adversary in the slot-bound game is an adversary in the general game whose choice of identity per pool is forced. So a correct version of Theorem 1 covers it [INFERRED]. The reduction is easier: the simulator knows the identity when it has to publish w, which is the case the barrier of §4 does not touch.

**Do not share (p0, p1) between candidates.** Dealing one (p0, p1) and a separate p3 per candidate looks cheaper. I found no attack on it, but the proof does not go through. After the released candidate's key is public, p0 + Â·p1 is computable from it and the public key, so the shared part is bound exactly as w is in §4. The simulator would have to know at dealing time which candidate will be released. Guessing costs a factor m per pool, and the guesses multiply over pools. With a full perturbation per candidate, only the released pool is ever opened and no guess is needed. [INFERRED; this is the mechanism behind v1's Attack 2 as L20 P2 re-reads it.]

**Forks.** The fork attack needs two different c0 on one perturbation [READ v1 proof §3.2]. If the identity is a function of the pool and w was fixed at dealing, two finalized blocks at one height give the same c0, and every honest validator's share is the same on both forks. The adversary sees one polynomial [INFERRED]. This matters for t = 2f+1; at t = f+1 a fork-capable coalition already holds S [READ v2 spec §0 #6].

**Timing.** Release still happens only after local decision [READ L12 §1.3]. With an outcome-independent identity the key is public once h is decided, and by safety the block at h is then fixed.

**Against v2.** v2 sends ω after decision and then ζ: decision plus two message delays, 31 KB plus 62 KB per validator [READ v2 spec §6–8, params §4]. For slot-bound identities ω moves to dealing time, and release is decision plus one delay with only ζ on the hot path.

### 3.2 Dealing: three changes

**(a) One combined polynomial per proof.** The dealer broadcasts the l projection values at 0 and, for a Fiat–Shamir challenge γ derived from the Merkle root and those values, the single polynomial P_γ = Σ γ_j·P_j. Each receiver checks its own evaluation and P_γ(0) = ⟨γ, v⟩. Use two or three challenges, or an extension field, because one challenge gives soundness 1/q and Fiat–Shamir can be ground. Broadcast per proof falls from l·(t−1) to 2–3·(t−1) field elements [INFERRED; standard batching; the V3S soundness game of ENP24 Def. 6 has to be re-proved with it].

**(b) Seed-derived shares.** A degree-(t−1) sharing leaves t−1 shares free, so t−1 receivers can derive their share from a pairwise seed and only n−t+1 need explicit shares. L1 already assumed this [READ L1 attack §4.6]; v2 lists it as optional [READ v2 spec §5].

**(c) Public-coin extraction.** All n validators deal one perturbation each, with V3S. After the accepted dealings are fixed by a decided block, a public coin expands to M ∈ Z^{L×n} with small entries. Pool l uses p_l = Σ_j M_lj·x_j, and every validator computes its share locally. One round of n dealings gives L pools.

- **Honest mask.** For the honest dealers H, the honest part of the L outputs is M_H·x_H. Its covariance is σ²·M_H·M_Hᵀ, which dominates (s_min(M_H)·σ)²·I. So every pool carries an independent spherical honest Gaussian of width s_min(M_H)·σ, plus an independent remainder that the reduction samples itself. The tools are the linear-image theorem for discrete Gaussians [READ GMPW20 2020/337 §1.2, Theorem 3.1 as described there] and the convolution lemma the v1 proof already uses in Hyb_4.
- **Numbers** [RAN `extraction_smin.py`, fixed honest set, 40 trials at n = 100 and 3 at n = 2000]:

  | n, honest | L | dealings per pool | s_min(M_H), min – mean |
  |---|---|---|---|
  | 100, 67 | 16 | 6.3 | 3.9 – 4.4 |
  | 100, 67 | 33 | 3.0 | 2.0 – 2.6 |
  | 2000, 1334 | 333 | 6.0 | 17.1 – 17.3 |
  | 2000, 1334 | 667 | 3.0 | 10.3 |

  As built, a pool has f+1 dealings and an honest mask of width 1·σ.
- **Three conditions.**
  - The coin must come after the dealings and the corruption set are fixed. An adversary that picks the corrupt set after seeing M drives s_min to 0.4–1.4 at n = 100, and to 0 for small L [RAN, greedy adversary]. So corruption is static, or dealers erase what they dealt before the coin is known.
  - M must not have all-odd entries. With M ∈ {±1} every output has the same parity, so two hints reveal S·(c0 − c0′) mod 2 exactly [RAN `packing_checks.py` (C)]. Use entries in {−1, 0, 1} and require M_H to generate Z^L.
  - Adversarial dealers still shift every pool by a known vector. Worst case (collinear, same sign) the total-to-honest ratio is (√|H| + f·γ)/s_min: 65–118 at n = 100 and 312–521 at n = 2000, against 265 and 5,329 as built. The coin's random signs help only at large f: with a 2^-40 tail bound the n = 2000 ratio is about 92 [INFERRED]. The pqtr-tske research notes reach the same conclusion on signs [READ `crates/pqtr-tske/research/params.out`, last line].

**Result** [RAN `dealing_costs.py`], per validator per pool, received:

| | as built | (a) | (a)+(b) | (a)+(b)+(c), L = n/3 |
|---|---|---|---|---|
| n = 100, K8 | 3.2 MiB | 1.5 MiB | 0.6 MiB | 54 KiB |
| n = 100, K10 | 4.1 MiB | 2.1 MiB | 0.8 MiB | 73 KiB |
| n = 2000 | 881 MiB | 67 MiB | 41 MiB | 191 KiB |

At n = 2000 the remaining cost is two-thirds broadcast (the combined polynomial has t−1 coefficients). Dealing W perturbations per dealer under one combined polynomial amortizes it further [INFERRED].

A sampled dealer set is the alternative. Sixty-four random dealers contain no honest one with probability 2^-104.6 at a one-third corrupt fraction [RAN]. It needs 64 dealings per pool, against 3–6 for extraction, and an unpredictable sample.

### 3.3 Packing: what fails, what works, and the trade it exposes

**What fails.** The report proposes packed sharing of width 100 "exclusively to the offline Prep perturbation pool (leaving the one-time long-term [S]_i sharing unpacked)" [READ `carbon-c1.md` §5].
- With S unpacked the release polynomial P(X) + S(X)·c0 does not evaluate to p_j + S·c0 at slot j, because S sits at 0 and p_j at e_j.
- If S is shared with the value S at every slot point, the release for pool j is a full polynomial, and its value at slot j′ is p_j′ + S·c0_j. The later honest release of pool j′ gives p_j′ + S·c0_j′. The difference is S·(c0_j − c0_j′): the fork attack with no fork [RAN `packing_checks.py` (A): S recovered].
- Converting packed to unpacked sharings needs unpacked double sharings, which cost what unpacked dealing costs [INFERRED].

So the "38.4 MiB → ~385 KiB" estimate has no construction behind it.

**What works.** Pack w NTT coordinates of the same pool into one polynomial. All of them are released together, so nothing else is exposed.
- Share p̂ (NTT of the dealer's short p) and Ŝ in blocks of w, at degree D0, with privacy D0 − w + 1.
- A public per-coordinate constant (an NTT coordinate of c0, Â or H2(id)) enters through its degree-(w−1) interpolant. The product has degree D0 + w − 1.
- Add a dealt zero sharing of that degree, so the released polynomial is uniform given its slot values.
- Any D0 + w shares give exactly the w values p̂_a + ĉ0_a·Ŝ_a [RAN `packing_checks.py` (B)].
- V3S survives: a projection is a sum over slots of a product polynomial, masked by a packed sharing whose slot values are uniform and sum to the Gaussian blinder [INFERRED, not run].
- The field has room. q is 2^53 or more, so slot points and party points never collide. The 3329-element field of the ML-KEM lane has that problem [READ L14 §1.3]; this one does not.

**The trade.** With privacy p, w slots, and e wrong shares corrected by unique decoding when all n respond:

> p + 2e + 2(w − 1) ≤ n − 1.  [INFERRED]

| | privacy p | wrong shares e | width w | ω, ζ per validator (d = 2592, 54-bit q) |
|---|---|---|---|---|
| v1, n = 100 | 66 | 16 | 1 | 17.1, 34.2 KiB |
| v2, n = 100 | 33 | 33 | 1 | 17.1, 34.2 KiB |
| n = 100 | 33 | 22 | 12 | 1.4, 2.8 KiB |
| n = 100 | 44 | 16 | 12 | 1.4, 2.8 KiB |
| v1, n = 2000 | 1333 | 333 | 1 | 17.1, 34.2 KiB |
| n = 2000 | 1135 | 333 | 100 | 175, 350 B |
| n = 2000 | 666 | 500 | 167 | 105, 210 B |
| n = 2000 | 666 | 333 | 334 | 52, 105 B |

[RAN `profile_t.py`, last block, for the widths.] At w = Θ(n) the total release traffic per identity is constant in n: n shares of size 1/n. That is the scale-free property for this family. The price is on the line above; v1 and v2 are its two unpacked corners.

Open under packing: per-share checks (VerParity multiplies by a second interpolant, so it needs base degree lower by another w − 1); and the long-term key shared at privacy p leaks linear relations to coalitions between p and the reconstruction threshold, as L12 §6 describes for ML-KEM [READ].

### 3.4 Ring: rank 1, 3-smooth degree

v1 chose rank 8–10 over degree 256. That costs a k×k matrix B̂ in mpk (61–122 KB), k² ring elements per DKG share (20.9–37.5 MiB per validator at n = 100, 759 MiB at n = 2000 [READ `carbon-c1.md` §3.3]), and a k×k "ModNTRU" trapdoor that its cited sources do not contain [L20 P1-5]. 2026/021 itself uses one ring element over degree 2048 with ring NTRU, and says it moved from module-NTRU to NTRU because NTRU is better understood at large q [READ 2026/021 §1.1 item 4].

v2 went to rank 1 and found degree 2048 too weak at its q (89 / 82 core-SVP), so it took 4096, "since … power-of-two cyclotomics have nothing in between" [READ v2 `params.md` §2–3]. That leaves 223 / 207 core-SVP bits and a 74 KB ciphertext.

There are degrees in between. Cyclotomics of conductor 2^a·3^b have degree 2^a·3^(b−1) and modulus polynomial X^d − X^(d/2) + 1: degrees 2304, 2592, 3072.
- NTRU trapdoor generation over 3-smooth conductors is worked out in Mitaka, which gives parameter sets at degrees 648, 768, 864 and 972 and states that 3-smooth conductors "only induce a loss of a factor √2 in the sampler quality" [READ 2021/1486 §1 and App. B.3].
- Module-NTRU trapdoors of general rank with an IBE application are in Cheon–Kim–Kim–Son, motivated by exactly this doubling problem [READ 2019/1468 abstract]. I did not check whether their trapdoor shape fits C1's k×2k identity block.
- Only the reduction needs the trapdoor. The protocol needs ring arithmetic modulo the trinomial and a prime q ≡ 1 modulo the conductor.

Rows from my model, n = 100, v2's conventions (rank 1, ν_b = 0, strict, κ = 128) [RAN `profile_t.py`]:

| degree | Q | dealing | log2 q | core-SVP key / ct | mpk | ciphertext | ω | ζ |
|---|---|---|---|---|---|---|---|---|
| 4096 (v2) | 2^40 | f+1 dealers, worst case | 62 | 218 / 203 | 31.1 | 72.9 | 31.0 | 62.0 KiB |
| 2592 | 2^40 | same | 61 | 120 / 112 | 19.4 | 45.7 | 19.3 | 38.6 |
| 2592 | 2^40 | extraction, L = 16 | 59 | 126 / 117 | 18.7 | 44.1 | 18.7 | 37.3 |
| 2592 | 2^30 | extraction, L = 16 | 54 | 143 / 132 | 17.1 | 41.5 | 17.1 | 34.2 |
| 2304 | 2^30 | extraction, L = 16 | 54 | 122 / 112 | 15.2 | 37.2 | 15.2 | 30.4 |
| 2304 | 2^30 | extraction, V3S slack 2 | 52 | 129 / 118 | 14.7 | 35.8 | 14.6 | 29.3 |

The same script gives 119 / 108 for v1 K10, whose ciphertext is 46.1 KiB and whose mpk is 115.7 KiB. So degree 2304 with extraction and Q = 2^30 matches v1 K10's margin at 37 KiB with a 15 KiB mpk.

Costs I did not quantify: the trinomial ring has a larger expansion factor than X^d + 1, about one bit in the noise bounds [INFERRED]; a rank-1 ring puts the full degree into the hint bound (the model includes this); and rank 1 means one forked pool, not k, gives the whole trapdoor.

### 3.5 Modulus diet

- **Release budget.** Each factor 2^10 in Q is 5 bits of q. v1's 2^46 is two million years at one release per second. Q = 2^30 is 34 years. With per-epoch keys (§3.9) even 2^24 is generous.
- **Dealer slack.** The worst-case "all corrupt dealers collinear at eight times the honest norm" term is 8.7 bits at n = 100 and 13 bits at n = 2000. Extraction divides it by s_min. A tighter V3S slack would do more: the pqtr-tske notes compute slack 6.9 from ENP24's constants at 256 rows [READ `params.out`]; v2 notes the slack for 384 rows is not derived [READ v2 `params.md` §5.2].
- **The factor d in the hint bound.** v2 reports that 2026/021's Lemma 10 prints B_hint without the factor d that KLSS23 and ENP24 require, which would make 2026/021's Table 1 optimistic by 5.5 bits in σ_p [READ v2 `params.md` §5.1; not checked by me]. If so, "under 30 KiB" is not available to anyone at these conventions, and the 36–46 KiB floor above is the honest number.
- **What it buys.** Over a 2304-degree ring, q falls from 61 to 52–54 bits. The ciphertext falls only from 40.6 to 36–37 KiB, because bit-dropping already tracks q. The real gain of a smaller q is margin, which can be spent on degree.

### 3.6 One combiner, a key that checks itself

A combined key is valid if and only if F_id·z̄ = t and ‖z̄‖ ≤ B_z, and anyone can check that against mpk [READ v1 defs §2.8]. So validators can send ζ to one or a few combiners; the combiner posts z̄ (about 30 KiB: z1 at log q − 6 bits, z3 at log q − 20, c0 at 12 bits per coefficient [INFERRED]); everyone verifies it. A combiner that posts nothing or garbage is a liveness fault and nothing more. L14 proposes the same for ML-KEM keys and has to add a commitment to z, because ek does not bind it [READ L14 §5 X2]. C1's key has no such free component.

Without it, at n = 2000 each combining validator receives 1,334 × 39.7 KB, about 50 MiB, of ζ and about 25 MiB of ω per pool [INFERRED]. This is the cheapest change on the list, and at n = 2000 it matters as much as dealing.

### 3.7 Robustness: choose the degree deliberately

L20 P0-3 shows that v1's "f non-kernel faults via VerParity" is no guarantee: a corrupt validator sends a kernel-preserving shift, and unique decoding at degree 2f corrects only 16 of 100. I add three points.

- **VerParity's real content** is that it ties a Pre-lie to a Rel-lie: a validator that committed a wrong ω must also send a wrong ζ to pass. That helps attribution only when the ζ errors are inside the decoding radius.
- **A middle corner exists.** With list decoding and KeyValid as the selector, f wrong shares are corrected up to degree 44 at n = 100 and 889 at n = 2000 [READ L12 §0 item 3 and §2.2, bound unread there]. That is privacy 44 with f-robust release, between v1 (66, 16) and v2 (33, 33). The interleaving of 6,000 codewords with common error positions does not help in the worst case, because the adversary can choose errors of rank one.
- **A poisoned w can be repaired and attributed if no release has happened.** The pool is burned and its Merkle leaves are opened; that reveals a perturbation that was never used. After a release this is forbidden, because it reveals S·c0 [READ v1 proof §3.3]. So the check that w is certified has to come before Rel, which is what v2's W-certificate does at degree f [READ v2 spec §7].

### 3.8 Forks

- Free with §3.1 for slot-bound identities.
- For content identities at t = 2f+1, K = 2 is the only proposal, and L20 P1-4 breaks the implemented 8-bit shift by grinding and notes that even a full-width shift has no proof: the mask (X^a − X^b)·p1 has embeddings as small as 0.012.
- With extraction, a second perturbation per pool costs one more output, not f+1 more dealings. So K = 2 or 3 becomes affordable if someone proves it.
- A rule that costs nothing: honest validators stop releasing under an mpk once two decision certificates for one height exist. It bounds the leak to the forks already made. With rank 1, one forked pool is already the whole key.

### 3.9 Release budget and forward security

- **The bound cannot be removed inside flooding.** Every release is a hint, and the mask must grow as √Q [READ KLSS23 2023/623 Thm 1 via v1 Lemma 1]. Removing it needs keys whose distribution does not depend on S (§5.3).
- **Proactive resharing of S** is linear and cheap, and protects against a mobile adversary if old shares are erased. It does not reset Q, because the hints are about S itself [INFERRED]. Erasure is necessary for any proactive scheme [READ L14 §1.6, citing 2026/1072].
- **Forward secrecy for unreleased identities.** A later compromise of S opens every identity ever encrypted to, including branches that never happened. The only remedy in this family is a new master key per epoch and erasure of the old shares; then unreleased identities of past epochs are gone for good. This is L13's forward branch secrecy at epoch granularity [READ L13 §1.1]. Per-slot granularity needs per-slot keys: construction A with a punctured schedule, the ML-KEM pool, or pqtr-tske.
- **The tension.** A sender encrypting to a height ten years out needs a key that lives ten years. Two keys solve it: a short-lived epoch key for traffic that resolves within the epoch, and a long-lived one, with a small Q and rare use, for far-future identities [INFERRED].
- **HIBE does not help.** Delegating a per-epoch trapdoor from a static root gives an epoch trapdoor whose entries are as large as a flooded key (about 2^40), and second-level keys flooded against it need a modulus near 2^100 [INFERRED]. 2026/3215 (HIBE from single NTRU relations) is in the catalog but not on disk; I listed it in WANTED.md.

---

## 4. The two-message structure and how far Theorem 2 reaches

L20 §4 already corrects Theorem 2: the ε² step fails against a simulator that guesses, and "any ROM simulator" means "any simulator that keeps (Â, B̂) uniform". I agree. What follows is the general form and its consequences.

**Barrier B** [INFERRED]. Take any scheme with these three properties.
1. Release is one message, computed by each validator from public data and its own state.
2. The released key is a public-coefficient linear function of long-term shares and of one-time shares dealt before the identity is known.
3. Each pool is released for at most one identity.

Then:
- The one-time shares have a public syndrome w_π that exists before the identity is known. If any single validator can compute its release, so can the adversary, so w_π and the challenge derived from it are public.
- There is a public relation, independent of the identity, between w_π and any released key. In C1′ it is z0 + Â·z1 + (B̂ − β)·c0 = w_π [READ v1 proof §2.2].
- A simulator without a trapdoor for that relation must know which identity will be released on π when it publishes w_π. With polynomially many candidate identities queried in advance it cannot.

So no reduction that ends in "the public matrix is uniform and the simulator holds no trapdoor for it" exists, unless the identity is known at dealing time.

**It is not specific to flooding.** Bendlin–Krehbiel–Peikert's threshold GPV is exactly a one-message scheme with offline precomputation. Shares of an exact Gaussian perturbation are prepared offline, its syndromes w̄ and w are revealed, and the online phase is local selection among pre-shared gadget samples [READ 2013/419 §3.2–3.3, Figures 3–5]. The key is an exact Gaussian over a public coset, so it leaks nothing about the trapdoor, statistically, with no release budget. Yet the same relation is there: A_{−H*}·x = w̄ holds for every output, because A_{−H*}·[R; I] = 0 [INFERRED from the definitions in Figure 3 and §3.1].

Two consequences.
- The simulator of their Theorem 3.3 draws w̄ "uniform and independent" after receiving x [READ Figure 6]. As written it appears distinguishable: the environment checks A_{−H*}·x = w̄, which holds in the protocol and fails for an independent w̄. The repair is w̄ := A_{−H*}·x, which works only because the simulator learns x before it announces w̄. If the syndromes are announced in an offline phase, as non-interactive online release needs, that order is not available. [INFERRED; I did not read their Appendix A, which realizes the offline phase.]
- So "one message for unpredictable identities" fails for the same reason in the exact-sampling family. The obstruction is the order of commitment and identity, not the Hint-MLWE technique.

**What escapes the barrier.**
- **Identity known at dealing** (§3.1). One message, proof unchanged.
- **A second identity-dependent phase.** v1 puts it on the vote path; v2 puts it after decision. Both are instances of "the identity-dependent part of the syndrome is revealed after the identity is fixed", which is what gives the simulator its per-identity trapdoor.
- **A proof that keeps a trapdoor for the master matrix.** Then the final step cannot be LWE on that matrix. Key unforgeability of such schemes is provable this way: the algebraic one-more MISIS problem reduces to MLWE and MSIS for adaptive adversaries, and it is the tool behind lattice threshold signatures whose first round is message-independent [READ Zhu–Tessaro 2025/436 abstract and §1; READ Oriole 2026/793 abstract]. A released key in C1′ is such a signature on the identity. What is missing is the step from "no one can forge a key for id*" to "ciphertexts to id* are hidden". I know no such step. [INFERRED]
- **Something outside "linear in pre-dealt shares":** witness encryption to a quorum certificate. Praxis reports 7.88 GiB ciphertexts for one statement [READ 2026/2971 abstract].

**Routes I tried that do not work** [INFERRED].
- Deriving the identity component from an oracle that takes w_π as input. The simulator must then answer for every candidate identity on π with one opening of w_π, and all candidates share one c0, which the adversary can see.
- Identity matrices of the form L_id·G for a fixed public G, so that H2(id)·p3 is computable from a published G·p3. Public computability is exactly what removes the freedom to equivocate.
- Letting the combiner choose among published masked values for a basis of c0. Honest combination becomes a density-one knapsack.
- A secret PRF key shared by all validators to derive the challenge. One corrupt validator knows it.

**C1′ itself.** No attack is known (L1; L20). Its sizes would be attractive: no u2 block, no p3, no Pre. My model gives about 22 KiB ciphertexts and 14 KiB release shares at strict conventions [RAN `params_model.py` part 7]. It should be described as "unproven and unprovable by the standard route", not as "impossible".

---

## 5. Beyond C1

### 5.1 The direction worked out: Profile T (slot-bound, extracted, packed)

Profile T is C1 restated as a time-lock and slot-release layer. Everything in it is in §3; this section puts it together.

**Setting.** n ≥ 3f+1. A privacy threshold p, a packing width w and a robustness target e on the line of §3.3. Ring R = Z[X]/(X^d − X^(d/2) + 1), d = 2304 or 2592, rank 1, q ≈ 2^54 with q ≡ 1 modulo the conductor and modulo a power of two large enough for the Shamir FFT.

**Keys.** As v2 §4, with Ŝ, Ŝ′ shared in packed NTT form at degree p + w − 1. The public key is b = β − (a·s + s′), accepted only when 2f+1 verification shares lie on one polynomial [READ v2 spec §4 step 5, which fixes L20 P0-1]. mpk is two seeds and one ring element, 15–19 KiB.

**Dealing, per batch of L pools.**
1. Every validator deals (p0, p1, p3), packed, with a V3S proof carrying 384 projections and 2–3 combined polynomials, and with seed-derived shares where possible.
2. A decided block fixes the accepted dealer set.
3. A coin fixed after that block expands to M ∈ {−1, 0, 1}^{L×n}. The batch is rejected and the coin re-drawn if M restricted to any n − f columns could fail to generate Z^L. This check and its probability have to be worked out.
4. Pool l is assigned to a slot-bound identity id_l. Validators exchange signed ω shares for id_l and certify w_l by agreement, as in v2 §7 but at dealing time.

**Release.** After the local decision of the slot, one signed message ζ_i with (z1, z3) packed. A combiner decodes, checks KeyValid and posts z̄.

**Content identities.** One extra pool per height for (h, block digest). ω after decision, then ζ, as in v2. Dealt by the same extraction.

**Sizes** [RAN `profile_t.py`, `dealing_costs.py`; d = 2592, Q = 2^30, q = 2^54 at n = 100 and 2^54–2^56 at n = 2000 depending on how adversarial dealers are bounded]:

| | n = 100, (p, e, w) = (33, 22, 12) | n = 2000, (666, 333, 334) | n = 2000, (1135, 333, 100) |
|---|---|---|---|
| ciphertext header | 41.5 KiB | 41.8–43.4 KiB | same |
| mpk | 17.1 KiB | 17.1–17.8 KiB | same |
| ω (at dealing time) | 1.4 KiB | 52 B | 175 B |
| ζ (the one hot-path message) | 2.8 KiB | 105 B | 350 B |
| dealing per validator per pool | about 5–10 KiB | about 1–5 KiB | about 2–6 KiB |
| posted key | about 30 KiB | same | same |
| core-SVP key / ct | 143 / 132 | 136–143 / 126–132 | same |

The dealing row is [INFERRED]: three to six dealings per pool, each a packed share of 3d/w field elements plus the projection shares and a share of the combined polynomials. I did not model the projection shares under packing; they are the dominant term at large w, and that is why the row is a range.

Against the baselines: the ciphertext is 0.56 × v2 and 0.9 × v1 K10; the hot-path message is 2.8 KiB against 62 KiB (v2) or 39 KiB plus a 19.5 KiB vote payload (v1 K10); dealing is two to five orders of magnitude lower than v1 counted per receiver.

**What must be proved, in order.**
1. Theorem 1 restated for |C| ≤ p, static, with one release per pool [L20 P0-2]. Not mine to fix, but everything rests on it.
2. Extraction lemma: for M drawn after commitment with M_H surjective onto Z^L, the pools' honest parts are independent spherical Gaussians of width at least s_min(M_H)·σ′, plus a remainder independent of them and of the secrets.
3. Packed sharing: the released polynomials are simulatable from their slot values and at most p shares, with the zero masks; packed V3S soundness and its leakage bound.
4. Batched V3S: soundness with combined polynomials under Fiat–Shamir.
5. Robust agreement on w at dealing time under packing, at degree p + 2(w−1).
6. Parameters with the lattice estimator over the trinomial ring, and the NTRU trapdoor quality at degree d.

**Risks.** Item 3 is where a subtle leak could hide: packing has already produced one in this project (§3.3) and one in the sibling lane [READ `IDEAS.md` carbon-tmlkem §1]. Item 2 fails silently if the coin can be ground. And the release budget and the 40 KiB ciphertext remain.

### 5.2 What Profile T does not fix

- A 40 KiB header per (sender, identity). For an encrypted mempool with one identity per height and 100 transactions per block, that is 4 MiB of headers per block; the ML-KEM pool pays 110 KiB. C1 is for arbitrary or far-future identities and for low volume. §6 says how the two fit together.
- The release budget.
- Two phases for content identities.

### 5.3 Spend the free multiplication: keys whose distribution does not depend on S

**Observation.** C1's selling point was that everything is linear, so the sharing degree could be 2f. L20 and v2 show the degree has to be f anyway. At degree f a product of two shared values has degree 2f, and the 2f+1 honest validators reconstruct it. One layer of secret-times-secret multiplication is available, and the design does not use it. [INFERRED]

**What it could buy.** Flooding exists because z = p + S·c0 depends on S. Two classical ways make the key's distribution independent of S, and both need a product of shared values.

**(a) Rejection sampling in preprocessing.** For a slot-bound identity, c0 is known at dealing time. Validators compute shares of z = p + S·c0 and evaluate a norm test on the shared z in MPC, repeating with a fresh p until it passes. They hold the accepted z in shares and release it after the decision.
- Release is then the opening of a stored value, exactly as in the ML-KEM lane.
- Threshold ML-DSA work moves rejection sampling into preprocessing in just this way [READ Beskar 2026/3023 abstract: "a method for moving most of the computation required by rejection sampling into preprocessing"].
- The mask needs to be about 12 times ‖S·c0‖ rather than √Q times larger. My rough estimate is q ≈ 2^36, a ciphertext of 14–18 KiB, and no release budget. [INFERRED, order of magnitude only; no parameter derivation.]
- The obstacle: the mask must have no adversarial offset, or the offset has to be covered by the rejection bound. Uniform masks summed modulo the box size are exactly uniform if one contribution is honest, but the reduction modulo the box is a comparison in MPC. The cost is thousands of comparisons per key, offline.

**(b) Exact Gaussian sampling with a fixed-width perturbation.** Mitaka's integer sampler generates the perturbation as p = ⌊A·x / (pL)⌉_r, where x is an integer Gaussian vector of fixed public width and A is a fixed secret matrix with A·Aᵀ equal to the required covariance [READ 2021/1486 §3.3, Algorithm 6; READ 2019/320 abstract]. In threshold form:
- x is a dealt Gaussian of public width, which is exactly what C1's dealing already produces;
- A is shared once, like S;
- A·x is one product of shares;
- the randomized rounding is "open the coset, add a pre-shared sample for that coset", which is how BKP13 makes its online phase local [READ 2013/419 §3.2.2].

The result would be a threshold GPV key with a polynomial modulus: no release budget, and ciphertexts of GPV-IBE size. Ducas–Lyubashevsky–Prest report 30 kbit at degree 1024 [READ 2014/794 Table 1]; with current estimates I would expect 4–8 KiB [INFERRED].
- The obstacles: generating A (an integral Gram root of a secret covariance) in MPC once per key generation; the online step for an NTRU basis needs B⁻¹ times the target, which is again secret-dependent, so the gadget trapdoor of BKP13 is the better base; and all of it must be robust at n = 100 and above. The threshold Falcon work is for three parties or all-but-one corruption and is not at this scale [READ 2026/1300 abstract].

Both variants inherit Barrier B. They are one-message only for slot-bound identities, where everything above is preprocessing. That is the case where the gain is largest: a time-lock IBE with a few-KiB ciphertext, no registration and no release budget.

**Relation to pqtr-tske.** That lane (in flight) deals an exact key per enumerated slot at q ≈ 2^19 with 2.7–3.4 KiB ciphertexts [READ `crates/pqtr-tske/research/params.out`]. It is the enumerated limit of (b): the same small modulus, but the sender must fetch a slot key that already exists. (b) keeps the small modulus and removes the fetch.

---

## 6. Combining the constructions under one interface

L13 §1 defines event-indexed policy encryption: a monotone access structure over atoms (authority, tag), an encapsulation key per atom that exists before the event, one release per atom [READ L13 §1.1–1.3]. All three constructions fit it, with one extension.

**Atom kinds.**

| kind | authority | tag space | atom ciphertext | secrecy threshold | sender needs |
|---|---|---|---|---|---|
| A (pqtr-sched) | one operator | enumerated, Merkle-committed | 1,136 B per operator per leaf | sender's choice | the operator's committed key for the slot |
| pool (pqtr-mpc) | validator quorum | enumerated, pre-generated | 1,136 B | f | the slot's ek, fetched |
| C1, slot-bound | validator quorum | any future slot | 36–46 KiB | p (f in v2) | mpk only |
| C1, content | validator quorum | any string | 36–46 KiB | p | mpk only |

**Interface.** `Key(com_A, τ) → ek` returns an ML-KEM key for the first two kinds and the pair (mpk, τ) for C1. `Enc` shares a body key over the policy with a linear scheme and wraps each share to its atom. `Rel` and `Ver` are per atom. Three things have to be added to L13's definition [INFERRED]:
1. **A preparation hook.** C1 atoms need `Prepare(τ)` (dealing, and for content tags the ω phase). It is the authority's business and invisible to senders and decryptors, but the interface must let an authority say "this tag is not releasable until prepared", and must state the timing rule: release only after local decision [READ L12 §1.2 V6].
2. **A conflict relation with consequences.** For A and the pool, releasing two conflicting tags is evidence. For C1 with content tags on one pool it also endangers the master key. The interface should expose `conflicts(τ, τ′)` and require the authority to refuse.
3. **Sender consistency across atom kinds.** Derive every atom's encapsulation coins and the sharing coefficients from the body key, and re-check the whole header after reconstruction, so every authorized set of releases gives the same plaintext or ⊥. C1 has the FO check, A has seed regeneration, and L12 §7 asks for the same in A.

**Dispatch for one chain.**
- Tag in the pre-generated pool and sender online: pool atom, 1.1 KiB.
- Tag is a future slot outside the pool, or the sender is offline: C1 slot-bound atom.
- Tag is a content condition: C1 content atom.
- Authorities chosen by the sender: A.

**Two compositions worth having.**
- **AND(pool, C1) for one event.** It is secret if either atom is. The collusion threshold is the larger of the two. This is a hedge between assumptions (FIPS 203 against large-modulus MLWE plus NTRU), paid for with the C1 header.
- **Event-major nesting.** A formula over events, each leaf a quorum atom, as L13 §1.3 recommends.

**What this says about C1's role.** The pool wins wherever it applies. C1 covers what the pool cannot name: slots not yet generated, and content. A sender that can wait to fetch a key never needs C1.

---

## 7. What to model and prove in Isabelle/CryptHOL

What exists: Isabelle2026, AFP and CryptHOL on the build host; a CryptHOL session for construction A (primitives, secrecy, evidence); a generic FO theory with open steps; a QROM plan [READ `../ISABELLE_READY`; L4 report §1–2; L5 report; L7 report, first sections]. The AFP Kyber development has a quotient-ring type that the L5 lane already uses [READ L5 report "What exists"; I did not open the AFP theories].

Ordered by value per week of work. Efforts are guesses.

1. **The algebra, as lemmas over R_q** (2–3 weeks).
   - Decomp correctness; the exact key relation with the first block recovered (v1 §2.7).
   - The "crucial invariant" of Hyb_5: F_id·z̄ = t − Δw in every sub-hybrid.
   - Attack 3: two releases on one pool give S·δc0, and k of them give S.
   - The (⋆) relation and the two-openings-give-MSIS step of Theorem 2.
   - The packing identities of §3.3, including the inter-pool leak as a theorem.

   These are ring identities, and they are where this project's specifications have gone wrong before. A mechanized attack is a theorem like any other and guards the specification.
2. **Shamir simulation as a reusable theory** (3–6 weeks). Any p shares of a degree-p sharing are uniform and independent of the secret; honest shares are a function of the secret and p shares; this lifts through public linear maps (ω, ζ, vk). Then the per-pool state machine with the one-release rule, as an invariant. This fixes what L20 P2 calls the mis-described "virtual C′", and every hybrid uses it.
3. **G-CONS** (1–2 weeks). The FO re-encryption check plus an oracle collision bound. Small and self-contained, a good first CryptHOL game for C1. Check the "one key decrypts, another gives ⊥" case explicitly: at v1 K8 the correctness target is 2^-40, so a sender can grind for it whenever two valid keys for one identity exist [INFERRED].
4. **The quorum facts** (2–3 weeks). At degree f among 3f+1 points, a polynomial with 2f+1 agreements is the honest one (v2's rule for mpk, w and the key). At degree 2f, 34 honest plus 33 corrupt points make a second polynomial with 67 agreements (Attack 1). Two certificates on one pool need f+1 equivocators.
5. **The hybrid skeleton of the restated Theorem 1** (2–4 months). Game hops in CryptHOL, with:
   - V3S as an ideal functionality;
   - MLWE, Hint-MLWE and NTRU as game-based assumptions;
   - every statistical lemma (smoothing, convolution, preimage sampling) as a named locale assumption with an explicit ε.

   What gets proved is the simulation: the order change in Hyb_4, the column hybrid in Hyb_5 and the oracle bookkeeping. The lattice analysis stays on paper and is visible as the assumption list.
6. **Not worth mechanizing now.** Hint-MLWE ≤ MLWE, the discrete Gaussian lemmas, and the meta-reduction's rewinding. CryptHOL has no discrete-Gaussian-over-lattices library and no rewinding lemma that I know of [INFERRED, unchecked]; each is months to years.

**What a reviewer would demand.** Not mechanization but [INFERRED]:
- a game that models decision certificates, so that one release per pool is a property of the game and not of the prose [L20 P0-2];
- the V3S and DKG theorems for the n and t actually used (ENP24 states robustness for T ≤ N/3 [L20 §1 item 1]);
- an honest statement of the loss (Q_H² times the NTRU advantage);
- the NTRU trapdoor object and where it comes from [L20 P1-5];
- a proof for the bit-dropped ciphertext, or no bit-dropping;
- a parameter script in the repository that reproduces every number [L20 P2];
- a QROM statement, or its explicit absence.

---

## 8. Open problems

1. **Does C1′ have an attack, or a proof from a one-more assumption?** The gap is the step from key unforgeability to ciphertext secrecy when the reduction holds the master trapdoor (§4).
2. **Extraction lemma with a biasable coin.** How many bits of grinding over M can the adversary have before s_min(M_H) or surjectivity fails with noticeable probability? Is a deterministic extractor possible, such as a fixed matrix every (n−f)-column submatrix of which is well-conditioned over Z?
3. **A tail bound for adversarial dealers.** The worst-case collinear term costs 8.7–13 bits. With signs fixed after commitment, what norm bound holds except with probability 2^-40, and is a liveness-only failure acceptable there?
4. **Per-share verification under packing**, or a proof that list decoding with KeyValid reaches f wrong shares under packing.
5. **K = 2**: a proof or an attack with a full-width shift, given the small embeddings L20 points out.
6. **The rejection-sampled and exact-Gaussian variants of §5.3.** A specification, an MPC cost, and parameters. First step: count the comparisons for (a) at d = 2304 and price them in the packed honest-majority engine the ML-KEM lane already has.
7. **The simulator in BKP13 Theorem 3.3** (§4). Confirm or refute, and read their Appendix A for when the syndromes are revealed.
8. **The factor d in 2026/021's hint bound** (v2 `params.md` §5.1). If v2 is right, 2026/021's Table 1 is optimistic.
9. **Slot-bound identities under other consensus protocols.** L12 checked Tendermint only.
10. **Adaptive corruption.** Extraction needs erasure by dealers; the rest of the proof is static.

---

## 9. What I did not read, and what I did not do

**Not read**
- The proofs of 2026/021 §5, ENP24 Theorems 3–7, KLSS23 Theorem 1 and 2026/1585 Theorem 1. I rely on v1's statements and on L20's reading of them.
- v2 `theorem.md` and `tests.md`. I read v2 `spec.md` and `params.md`.
- `carbon-tmlkem.md`. I know that lane through `carbon-c1.md` §4, `IDEAS.md` and L14.
- L19, which v2 cites; L16 and L17 beyond two greps; L12 §2, §3.1, §3.3–5 and §4; L13 beyond §0–1.
- Hermine, Lapiha–Prest and Boneh–Laufer–Tas: nothing beyond what L1 quotes.
- 2026/3130, 2026/3215 and 2026/3112: in the catalog, not on disk; listed in `../WANTED.md`.

**Read only in part**
- 2026/021: abstract, §1, §7 (parameter selection, Table 1).
- ENP24 2024/959: V3S algorithms (Fig. 4), §6.2–6.4.
- BKP13 2013/419: abstract, §1, §3.1–3.3 with Figures 3–6, Lemma 3.2, Theorem 3.3. Not Appendix A.
- Mitaka 2021/1486: abstract, §1, Algorithm 6 and Theorem 3, §7.2.1, App. B.3.
- GMPW20 2020/337: §1.2 only. AGHS 2012/714: Theorem 3 only.
- DLP14 2014/794: Table 1 only.
- Abstracts only: Zhu–Tessaro 2025/436 (plus §1), Oriole 2026/793, CTZ 2024/467, threshold Falcon 2026/1300, Beskar 2026/3023, Triptych 2026/3084, 2026/814, Pilvi 2025/1691, TalonG 2026/303, 2019/1468, 2019/1456, 2019/320, 2026/1627, 2026/2121, 2026/2273, 2026/2971, 2026/2919, 2026/2841, 2026/2948, PQ-WOMBAT 2026/3366.
- pqtr-c1 source: `params.rs`, the head of `v3s.rs`, the byte accounting in `dkg.rs`, `finalize_identity` in `bft.rs`, the print statements of `c1_bench.rs`.

**Not done**
- No Rust was built or run (no compilers on this machine, by the project's rule).
- No lattice-estimator run. Every hardness figure is core-SVP from a primal-uSVP formula, used for comparison only.
- The parameter model is calibrated to four points and carries a 1.15-bit fudge. Its bit-dropping is a fixed-offset heuristic. Treat sizes as ±5% and moduli as ±1–2 bits.
- The extraction numerics used ±1 entries with a 2:1 sign bias, a sampling slip in my script. The {−2..2} runs agree for the fixed honest set, so I did not re-run; the script took 18 minutes of multi-core time. The parity pitfall is real for any all-odd matrix.
- Packed V3S, the surjectivity test for M, and the dealing cost under packing are not modelled.
- Sizes in §5.3 are order-of-magnitude estimates with no parameter derivation.
- Three Kagi searches (`search/s1–s3.txt`); they returned nothing that changed a conclusion.

## Files

- `scripts/params_model.py` → `params_model.out`: noise and size model, core-SVP, design sweeps.
- `scripts/profile_t.py` → `profile_t.out`: rank-1 rows for degrees 2304, 2592, 3072; packing widths.
- `scripts/dealing_costs.py` → `dealing_costs.out`: dealing traffic as built and under changes (a)–(c); sampled-dealer probabilities; DKG sizes.
- `scripts/extraction_smin.py` → `extraction_smin.out`: smallest singular values of the honest submatrix.
- `scripts/packing_checks.py` → `packing_checks.out`: inter-pool packing leak, intra-pool packing, parity leak.
- `txt/`: extracted paper texts. `search/`: Kagi output.
