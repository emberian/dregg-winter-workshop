# L12: raising the release threshold of threshold ML-KEM to a full quorum (2f+1 of 3f+1)

L12, 21 December 2026. Research lane for the consensus-release paper. Tags: **[READ source §]** = I read it there; **[RAN script]** = I ran it, output saved next to the script; **[INFERRED]** = my own derivation or arithmetic. A claim I hold only from memory is tagged [INFERRED, unread]. Scripts are in `scripts/` (run with `python3 -I`); every `*.out` file is the saved output of the script whose name it starts with.

Notation: n = 3f+1 validators, f Byzantine at most for consensus. A slot key is an ML-KEM-768 pair (ek, dk); s ∈ [−2,2]^768 is the secret, t̂ = Â∘ŝ + ê. A degree-d Shamir sharing over F = GF(3329) is written [s]_d; d colluders learn nothing and d+1 shares reconstruct. KeyValid is L9's check that s and e = NTT⁻¹(t̂ − Â∘ŝ) lie in [−2,2].

## 0. Verdict

1. **The threshold is decided in three places, not one.** Release verification is one of them. The other two are the generation protocol and the moment at which a share is released. [INFERRED §1]
   - *Timing.* A share that rides on the precommit for the block that realises outcome X can be collected for an outcome that is never decided. In Tendermint an adversary with f validators and control of message delay obtains 2f honest shares plus its own f for an outcome that loses, without signing anything slashable. No threshold up to 3f survives that. Shares must be released after the validator has locally decided the block (for CometBFT: in the vote extension of the next height). [RAN `tendermint_exposure.py`; READ arXiv:1807.04938 Alg. 1; READ CometBFT ABCI++ spec]
   - *Generation.* A degree-2f sharing produced by L9's MPC is still only f-private against validators who pool their generation views, because the bits were shared at degree f. Information-theoretic generation stops below n/2. Privacy against 2f colluders at generation needs a computational (oblivious-transfer type) multiplication. [READ HLMR 2011/094 Thm 1; INFERRED §4]
   - *Release.* At d = 2f the 2f+1 honest shares carry zero redundancy. Bad shares cannot be located by coding alone, and (new) they cannot be attributed even after dk is public. [RAN `decode_hints.py` pattern `frame`]
2. **Two release routes work and are cheap.**
   - **Route D, no commitments:** the 768 coefficient sharings fail together, so the syndrome matrix reveals the error subspace V (dimension r ≤ f), s is known modulo V, and the rest is an LWE instance of dimension r that lattice reduction solves. At n = 100, D = 66, with 33 arbitrary wrong shares, the key is recovered in 1–7 s by LLL in every one of the 16 saved runs over five adversarial patterns. LLL alone works to n = 199 and fails at n = 250. It gives the key but no attribution, and it does not survive packing. [RAN `decode_hints.py`]
   - **Route F, commit then fingerprint:** each validator hash-commits its release shares for an epoch, then publishes one masked linear fingerprint per key; the n fingerprints of a key must lie on one degree-2f polynomial. A release share is then publicly checkable with one hash and one inner product. Cost per validator per key is about 60–120 B at generation and 0–64 B at release, hash-only, at n = 100 and at n = 2000. [INFERRED §3.2; RAN `fingerprint_check.py`, `thresholds_costs.py`]
3. **The root's three starting points, tested.**
   - "Any share inconsistent with dk is provable misbehaviour": **false at d = 2f** without commitments made at generation. f corrupt validators can send shares that lie on a second degree-2f polynomial with the same constant term and the same agreement count (67 of 100). [RAN]
   - "Guruswami–Sudan plus KeyValid decodes somewhat past the unique radius": GS adds 2 errors at n = 100 (18 against 16) and 34 at n = 2000 (367 against 333). It reaches f only for D ≤ 44 and D ≤ 889. [RAN `thresholds_costs.py`; GS bound INFERRED, unread]
   - "Publishing Â·ŝ_j + ê_j leaks": **refuted** when ŝ and ê are shared with independent polynomials of the same degree d (perfectly simulatable up to d colluders), **confirmed** when ê stays at a lower degree (privacy falls from 2f to f) or is absent (total leak). In every variant the value binds nothing, because Â is square and invertible. [RAN `leak_check.py`]
4. **Full quorum is reachable; the generation step for it is a sketch, not a proof.** With the recommended release layer, the number of silently colluding validators needed to decrypt early is f+1 with L9's generation, ⌊(n−1)/2⌋+1 with honest-majority generation with abort (50 of 100, 1000 of 2000), and 2f+1 with a 2f-private generation (§4.3), which I cost at 0.4–2 MB per validator per key, independent of n. [INFERRED]
5. **Construction A already has all of it** except small ciphertexts: the sender picks t = 2f+1, keys are generated locally, and a released seed checks against the committed ek. The timing finding applies to A as well. [INFERRED §7]

## 1. The problem as a definition

### 1.1 Three adversaries

- **Byz(f).** Corrupts at most f validators for the whole execution. They deviate arbitrarily in generation, consensus and release, and the adversary schedules messages before the network stabilises (GST). [INFERRED]
- **Exposure.** Byz(f) additionally sees every release share that an honest validator sends for any reason. This is the "dual-threshold" or "high-threshold" model of the discrete-log literature: an (n, k, t) sharing has t corrupt servers and reconstruction threshold k with n − t ≥ k > t [READ CKLS 2002/134 §3.1]; the adversary corrupts f and the reconstruction threshold is 2f+1 [READ Kokoris-Kogias et al. 2019/1015 abstract; READ Das et al. 2022/1389 abstract and §1]. In 2019/1015 the second dimension of the bivariate polynomial exists "to enable recovery of the shares of the secret from any group of f + 1 honest participants" [READ 2019/1015 §3.2]. A mechanism by which f+1 parties recover another party's share cannot be private against f+1 pooled views, so high threshold in that literature is a statement about f corruptions plus exposed shares, not about larger coalitions. [INFERRED; I did not read their secrecy proof]
- **Col(c).** A coalition of c ≤ 2f validators pools everything its members ever saw, including generation transcripts. This is what "resilience to full-quorum collusion" asks for. [INFERRED]

### 1.2 Definition: verifiable release sharing at threshold d+1

A scheme has algorithms Gen (interactive, outputs ek, shares sh_j and public data com), Rel_j (outputs a release message for a slot), Ver(com, j, slot, message) ∈ {0,1} and Comb. It must satisfy:

- **V1 Completeness.** An honest validator's release message is accepted.
- **V2 Share soundness, against Byz(f).** If Ver accepts a message from j, the share in it equals the value at α_j of the unique degree-d polynomial through the honest validators' shares, except with negligible probability.
- **V3 Robust release, against Byz(f).** Once the honest validators have released, anyone computes dk from public data. "Anyone" matters: dk checks itself against ek, so it is enough that one honest party can compute it and publish it. [INFERRED]
- **V4 Secrecy, against Col(d).** ek, com, every public message of Gen and the full views of d validators are simulatable from ek alone.
- **V5 Attribution.** A signed release message that Ver rejects is evidence against its signer; no honest validator can be made to produce one.
- **V6 Certificate-bound release (timing).** An honest validator runs Rel for slot (h, X) only after it has decided a block at height h whose outcome is X.

Consequences [INFERRED]:
- With V6 and at most f Byzantine validators, honest shares exist only for decided outcomes. The exposure adversary gains nothing, and any d ≥ f gives "sealed unless finalised".
- With V4 at d = 2f and V6, a coalition of c ≤ 2f validators needs 2f+1−c honest shares, so at least one honest validator must have decided (h, X). A commit certificate for X then exists and is held by an honest party. If the coalition later finalises X′ ≠ X at h, two certificates exist and at least f+1 signers equivocated. This is the form of Wu's slashable secrecy [READ via L3 §3 item 14, not read by me] that the construction can actually deliver.
- A coalition of 2f+1 can decrypt silently. That bound is optimal, because 2f+1 honest validators must be able to reconstruct.
- V2 with d = 2f cannot come from the code. n − f = d + 1, so any 2f+1 shares are consistent with some polynomial. It needs data fixed at generation (commitments, MACs) or a secret that validates itself.

### 1.3 Why the share cannot ride on the finalising vote

The outline's model says a vote for the block that finalises X carries the share for (t, X), and L9 §2.4 releases "in the finalizing vote" [READ OUTLINE Model; L9 §2.4]. In CometBFT a vote extension is attached to a non-nil precommit, produced when the validator locks the block, before it knows whether the block will be decided [READ ABCI++ spec, "When does CometBFT call ExtendVote?"].

Tendermint lets an honest process precommit different values in different rounds of one height. A process that sees a proposal and 2f+1 prevotes for v in its current round locks v and precommits v with no condition on its previous lock [READ arXiv:1807.04938 Alg. 1 lines 36–41]. The lock only restricts prevotes [READ lines 22–33].

Execution, one height, four rounds, honest groups A (f), A′ (f), c (1), Byzantine Z (f) [RAN `tendermint_exposure.py`; every honest step is asserted against the guard of the line that licenses it]:
1. Round 0: v is proposed. A, c and Z prevote v. Only A sees the 2f+1 prevotes in time and precommits v.
2. Round 1: Z proposes v′. A′, c and Z prevote v′. A sees those 2f+1 prevotes (a polka), re-locks and precommits v′.
3. Round 2: Z re-proposes v with valid round 0. A′, c and Z prevote v. A′ sees the polka and precommits v.
4. Round 3: Z re-proposes v′ with valid round 1. A, c and Z prevote v′; A, c and Z precommit v′. v′ is decided.

Result: 2f honest validators (A and A′) have sent a precommit, and so a share, for v, and v′ is decided. With its own f shares the adversary holds 3f of 3f+1 shares of the key for outcome X(v) (99 of 100). Z never signs two values in one round. [RAN: "n=100 f=33: decided value = v2; honest validators that sent PRECOMMIT for the other value v: 66 … largest threshold this breaks: 99"]

Consequences [INFERRED]:
- For keys indexed by (height, outcome), release in the precommit is unsafe at every threshold up to 3f, with f Byzantine validators and asynchrony before GST. Raising d to 2f does not repair it.
- The outline's accountability rule ("shares for two outcomes of one round are self-proving evidence") would slash honest validators A, who legitimately precommitted v and then v′.
- Outcome-independent slots ("height h reached") have a milder form of the same hole: the key is public once enough honest validators have precommitted anything at h, while the adversary can still steer which block is decided at h.
- Per-(height, round, outcome) keys would fix it, but the sender cannot know the round.
- Fix (V6): the share for (h, X) goes into the vote extension at height h+1, or into a separate message sent after the local commit of h. CometBFT then lets the application reject a precommit whose extension fails verification [READ spec, VerifyVoteExtension: on REJECT the node "will deem the Precommit message invalid and discard it"]. With publicly verifiable shares, block h+1 cannot commit without 2f+1 valid shares for the slots of h. Release has the liveness of the chain, one block late.
- C1 already releases "one message after finality" [READ L1 attack §4.2 item 6]. Construction A as outlined has the same exposure for its seeds.

I checked Tendermint only. HotStuff-family and Solana vote rules are not examined.

## 2. The root's starting points, tested

### 2.1 "After release dk is public, so any share inconsistent with it is provable misbehaviour"

False at d = 2f unless shares were committed at generation. [RAN `decode_hints.py 100 frame`]

- Let H1 be any f+1 honest validators and Δ(x) = x · Z_{H1}(x) · g(x) with Z_{H1} the vanishing polynomial of H1 and deg g ≤ f−2. Then deg Δ ≤ 2f, Δ(0) = 0 and Δ vanishes on H1. Corrupt validators send S(α_j) + Δ(α_j)·W for any direction matrix W. They need no honest share to do it.
- S + Δ·W is a degree-2f sharing of the *same* secret that agrees with the f corrupt shares and the f+1 shares of H1. The true polynomial agrees with the 2f+1 honest shares. Both have agreement 2f+1. [RAN: "true polynomial agrees with 67 shares, alternative polynomial agrees with 67 shares, alternative constant term == s: True", three seeds]
- An observer who knows dk cannot tell whether the f corrupt validators or the f honest validators outside H1 lied. It exists for f ≥ 2.
- At d ≤ f the claim is true: two polynomials that each agree with n − f shares coincide when 2(n − f) − n ≥ d + 1. [INFERRED]

### 2.2 "List decoding plus KeyValid decodes somewhat past the unique radius"

[RAN `thresholds_costs.py` §1; the Guruswami–Sudan condition agreement² > n·D is INFERRED, unread]

| n | f | D = 2f | unique radius | GS radius | needed | largest D where GS corrects f |
|---|---|---|---|---|---|---|
| 100 | 33 | 66 | 16 | 18 (0.55 f) | 33 | 44 (1.33 f) |
| 400 | 133 | 266 | 66 | 73 | 133 | 178 |
| 1000 | 333 | 666 | 166 | 183 | 333 | 444 |
| 2000 | 666 | 1332 | 333 | 367 (0.55 f) | 666 | 889 (1.33 f) |

- GS is far short at D = 2f. It cannot do better in principle: §2.1 gives exponentially many codewords at the honest agreement.
- GS ignores that the 768 coefficient sharings share their error positions. Using that, and KeyValid as an LWE relation and not as a filter on a list, reaches f errors at D = 2f for moderate n (Route D, §3.1).

### 2.3 The trap: publishing T_j = Â·ŝ_j + ê_j

[RAN `leak_check.py`: rank computation over GF(3329) with a toy dimension 3 in place of 768, n ∈ {7, 10, 13}; "leak" is the number of dimensions of s fixed by the view]

| variant | leak for coalitions of size c |
|---|---|
| V1: ŝ and ê shared with independent polynomials of the same degree d = 2f | 0 for every c ≤ 2f; everything at 2f+1 |
| V2: ŝ at degree 2f, ê at degree f | 0 for c ≤ f; **everything at f+1** |
| V3: no ê (T_j = Â·ŝ_j) | everything at c = 0 |

- V1 argument [INFERRED]: T(x) = Â·S(x) + E(x) has constant term t̂ and uniform higher coefficients, because the coefficients of E are one-time pads. A coalition's S-shares are uniform, and its E-shares are then fixed by T. The view is perfectly simulatable from t̂. Opening t̂ from degree-2f shares is therefore safe.
- V2 is the real trap. It happens if the stored sharing is raised to 2f while e is left at the generation degree: the top f coefficients of T are Â·a_k with no mask, Â is invertible, so those a_k are public and S has only f+1 unknown coefficients.
- Independent of leakage, T_j binds nothing: for any s′ the pair (s′, T_j − Â·s′) opens it, and even with a shortness requirement on the second component every short w gives the opening s_j + Â⁻¹w. A commitment to a uniform share cannot be an LWE sample with a square matrix. [INFERRED]

## 3. Routes to robust release at d = 2f

Costs are per validator per key. "recv" is what one validator receives when all n validators send. [RAN `thresholds_costs.py` §4 unless tagged]

| route | reaches | n = 100 | n = 2000 | assumptions | breaks when |
|---|---|---|---|---|---|
| D decode with hints | 2f, robust, no attribution | 0 B extra; LLL, lattice dim 79–173, 1–7 s | not usable (rank up to 666, ≈140-bit by estimate) | none beyond ML-KEM's own key uniqueness | n ≳ 200 with LLL (≈ 400 with BKZ, estimate); packing |
| F commit + fingerprint | 2f, robust, public, attributable | gen +58 to +116 B, recv 1.7–2.2 kB; release +0 to +64 B | gen +58 to +116 B, recv 33–44 kB; release +0 to +64 B | hash (ROM); ≤ f Byzantine; unpredictable challenge | challenge grindable with a small fingerprint field; dispute path needs dealer commitments |
| M pairwise MAC tags | 2f, robust, designated verifier | release +0.6 to +1.65 kB, recv 0.18–0.28 MB | release +12 to +33 kB, recv 26–68 MB | statistical, 1/\|K\| per verifier; needs pairwise authenticated generation | n² tags per key |
| B degree backoff | 4f/3 (45 of 100; 890 of 2000), robust, no attribution above D = f | 0 B extra; GS decoding under attack | 0 B extra | none | stops at 1.33 f by construction |
| P PQ PVSS as dealing layer | 2f for one dealer's sharing only | 0.43 MB per dealing, 14.7 MB per shared element | 8.7 MB per dealing, 5.8 GB per shared element | ROM + lattice IBE (2026/813) | hash commitments do not aggregate over dealers |
| L lattice commitment + opening proof per share | 2f, public | ≥ 14 kB per share, recv ≥ 1.4 MB | recv ≥ 28 MB | MSIS/MLWE | cost; shares are not short |
| H hash commitment computed in MPC | 2f, public | 34.6 M AND gates per key (5,400 × keygen) | 691 M (108,000 ×) | hash | cost |
| S hash-based SNARK of commitment consistency | 2f, public, non-interactive | one proof per validator per epoch, 56–187 KiB | same | hash (ROM) | prover engineering; not needed given F |

Post-quantum status [INFERRED]: D, B and M use no computational assumption at release. F, H and S rest on a hash function only. L rests on MSIS/MLWE. In P, 2026/813 is post-quantum with a classical-ROM proof [READ Theorem 5.1], and 2021/1397 has post-quantum secrecy but discrete-log soundness [READ §1].

### 3.1 Route D: decode without verification (syndrome space plus LWE hints)

**How it works.** [INFERRED; RAN `decode_hints.py`]
1. Stack the received shares as Y = C + E, an n × 768 matrix. Every column of C is a codeword of RS[n, D+1]. E is nonzero only in the e ≤ f corrupt rows.
2. S = H·Y = H_J·E_J, with H the parity check (ρ = n − D − 1 rows). At D = 2f, ρ = f ≥ e, so H_J has full column rank and rowspace(S) = rowspace(E) =: V. Its dimension r ≤ e is the rank of the error matrix.
3. Interpolating any D+1 received rows gives s̃ = s + v with v ∈ V. So s is known modulo V: 768 − r exact linear relations mod q.
4. Put a basis B of V in reduced row echelon form with pivot set P. Then s = c + x·B with c = s̃ − s̃_P·B and x = s_P ∈ [−2,2]^r. The 768 − r other coordinates of s and the 768 coordinates of e = t − A·s are small. This is LWE in dimension r with a small secret and 1536 − r samples.
5. Kannan embedding and LLL; accept the vector that passes KeyValid.

This is the Metzner–Kapturowski observation for interleaved codes (a full-rank error matrix exposes its row space through the syndrome) [READ only as search snippets of arXiv:2409.18488 and 2411.19101; papers not read], combined with modular hints on an LWE secret in the sense of Dachman-Soled et al. [READ 2020/292 §4, Definition 22 and the list of hint types]. Two searches found no prior use of the combination for share reconstruction; that is weak evidence.

**Experiment.** Full-size key (768 coefficients, CBD₂ secret and error), uniform 768 × 768 matrix A in place of the NTT-domain module matrix, D = 2f, exactly f wrong shares, LLL from PARI/GP. [RAN]

| n | f | pattern of the f wrong shares | rank r | lattice dim | LLL time | key recovered |
|---|---|---|---|---|---|---|
| 100 | 33 | independent uniform garbage | 33 | 173 (79 tuned) | 6.1–6.5 s (1.1 s) | yes, 4 of 4 |
| 100 | 33 | one common direction | 1 | 45 | 0.0 s | yes, 3 of 3 |
| 100 | 33 | 16 share a direction, 17 independent | 18 | 113 | 1.3 s | yes, 3 of 3 |
| 100 | 33 | errors confined to 33 coordinates | 33 | 173 | 2.9–3.6 s | yes, 3 of 3 |
| 100 | 33 | the framing attack of §2.1 | 32 | 169 | 5.6–5.8 s | yes, 3 of 3 |
| 151 | 50 | independent garbage | 50 | 241 | 19.7 s | yes |
| 199 | 66 | independent garbage | 66 | 305 (177 tuned) | 40 s (15 s) | yes |
| 250 | 83 | independent garbage | 83 | 194, 244, 373 | — | **no** (LLL returns only q-vectors) |
| 301 | 100 | independent garbage | 100 | 251 | — | **no** |

**What it guarantees.** For every error matrix with at most ρ wrong rows, steps 1–4 are exact linear algebra, and the true key is the only point of s̃ + V that passes KeyValid (L9's uniqueness count 2^−5423 holds in any coset) [INFERRED]. The adversary's only lever is r. It cannot plant short vectors: a nonzero v ∈ V with v and A·v both short would be a second short solution of the key equation. [INFERRED]

**Thresholds and limits.**
- d = 2f, robust against f wrong shares, for n ≤ 199 with plain LLL. [RAN]
- Beyond that the estimate for the stronger reduction needed (BKZ) is block size ≈ 14 at r = 100, 26 at r = 133, 80 at r = 166, 220 at r = 333 and 530 (about 140 bits) at r = 666 [RAN `thresholds_costs.py` §2; the model is the 2016 uSVP estimate with small-block constants from memory, and it said LLL would still work at r = 83, which the experiment contradicts]. So: practical to n ≈ 300–400 with BKZ (not run), impossible at n = 2000.
- No attribution (§2.1). f validators can force the lattice step at every release for free.
- z has no validity relation. An error confined to a z coordinate is undetectable. Fix: do not share z; set z = H("z" ‖ ek ‖ ŝ). dk is never used before it is public, so implicit rejection only needs z to be unknown before release and agreed after it. [INFERRED]
- Packing defeats it. With ℓ secrets per polynomial each slot sees the error through a different interpolation functional, so the unknown has dimension up to r·min(ℓ, f) (396 at n = 100, ℓ = 12). [INFERRED, not run]
- With slack (D = 2f − c) the syndrome also locates errors of rank ≥ f/c for generic error matrices; for adversarial ones I have no bound. [INFERRED, not run; open problem 3]

### 3.2 Route F: commit, then masked linear fingerprint (recommended)

This is the root's "share posted with a commitment the MPC can check linearly", made concrete.

**Protocol**, per epoch, K = GF(3329^m) [INFERRED]:
1. *Dealer commitments.* Every dealer of the generation MPC Merkle-commits the sub-shares it sends (one leaf per receiver and key). Receivers check their leaves and complain as in hash-based VSS.
2. *Mask.* For every key b the MPC also produces a random degree-2f sharing [μ_b] over K (m sharings over F; linear, no multiplication).
3. *Share commitment.* Validator j posts a Merkle root R_j over leaves H(j, b, σ_{j,b}, μ_{j,b}), where σ_{j,b} is its release share vector for key b. σ_{j,b} and μ_{j,b} are uniform and secret, so no separate salt is needed.
4. *Challenge.* After all roots are final, ρ_b ∈ K^768 is derived from a beacon.
5. *Fingerprint.* j posts ψ_{j,b} = ⟨ρ_b, σ_{j,b}⟩ + μ_{j,b} ∈ K.
6. *Low-degree test.* Key b is certified if the posted points (α_j, ψ_{j,b}) lie on one polynomial of degree ≤ 2f. A validator that posts no root or no fingerprint is excluded for that key and penalised.
7. *Dispute, only if step 6 fails.* The stored share is a public affine function of dealt sub-shares (bits are (c⁻¹·x + 1)/2, CBD sums are linear; the opened squares are public constants). So each dealer opens the fingerprint polynomial of its own dealings under the pulled-back challenge, receivers check their point against step 1, and the sum gives the true Ψ_b. Whoever posted a different ψ is identified.
8. *Release.* j sends σ_{j,b} and the Merkle path. The verifier computes μ′ = ψ_{j,b} − ⟨ρ_b, σ⟩ and checks the leaf hash. μ and the salt are not sent.
9. *Combine.* Any 2f+1 accepted shares interpolate; KeyValid is a sanity check.

**Why it is sound** (V2) [INFERRED; RAN `fingerprint_check.py` for the four behaviours]:
- The 2f+1 honest fingerprints are true and determine Ψ_b = ⟨ρ_b, S_b⟩ + M_b. If all posted fingerprints lie on one degree-2f polynomial, it is Ψ_b, so every posted fingerprint is true. "All consistent" has no ambiguity; only "not all consistent" needs step 7.
- An accepted opening hashes to a leaf fixed before ρ_b existed. Its fingerprint equals the true one. A committed value different from the true share passes with probability 1/|K| over ρ_b.
- A validator that committed garbage cannot open at all. It becomes an erasure and incriminates itself. [RAN case 3]
- Without step 7, f validators who see the honest fingerprints first can put theirs on a second polynomial through f+1 honest points, and the test cannot say who lied. [RAN case 4]

**Why it leaks nothing** (V4) [INFERRED]: Ψ_b is a uniformly random polynomial given the coalition's own shares, because M_b(0) is uniform and independent of 2f points of M_b. The leaves are hashes of inputs that are uniform given the coalition's view: an honest validator's share is itself uniform to any 2f others, and μ adds to it. Generating [μ_b] is linear (hyper-invertible extraction with n − 2f outputs per n dealings), so it is 2f-private information-theoretically whatever the generation rung.

**Cost** [RAN `thresholds_costs.py` §4]:
- Conservative variant: m = 11 (128.7-bit K, 16.5 B), 32-byte hashes, one Merkle root per validator per epoch. Generation +115.5 B sent per key (16.5 B fingerprint, 99 B of mask dealing); release +64 B (amortised path for consecutive leaves; 416 B worst case at 7,200 keys per epoch).
- Lean variant: m = 4 (46.8-bit K, 6 B), 16-byte leaves posted per key. Generation +58 B; release +0 B. Needs a challenge the proposer cannot grind, such as L9's hash of a previously released dk. 16-byte hashes are enough because a collision only gives the committer two candidate openings, each of which still has to hit the fingerprint. [INFERRED]
- Received per validator per key: 1.65–2.2 kB at n = 100, 33–44 kB at n = 2000 at generation; release traffic rises from 120.0 to 126.4 kB (n = 100) and from 2,400 to 2,528 kB (n = 2000) unpacked.
- With packing the share shrinks but the overhead does not: 100.5 → 164.5 B per vote at n = 100, ℓ = 12, and 7.5 → 71.5 B at n = 2000, ℓ = 223 in the conservative variant; unchanged in the lean variant.
- The dispute path costs n·(2f+1) elements of K per disputed key and is paid only when someone cheats and is then identified.

**Assumptions.** A hash modelled as a random oracle for hiding and (multi-)collision resistance; at most f Byzantine validators for V2 and V3; a challenge unpredictable at commitment time. Post-quantum in the same sense as any hash commitment.

**Where it breaks.**
- With more than f validators deviating in step 5, robustness is lost; privacy is not. [INFERRED]
- The dispute path is specified only in outline; its complaint handling is the standard one of hash-based VSS (2026/813 uses the same hash-plus-linear-check pattern for one dealer [READ §5 protocol figure]) and has not been written out for hyper-invertible extraction.
- It does not carry to schemes whose release is a fresh linear combination involving a long-term secret (C1, §7).

### 3.3 Route M: pairwise information-theoretic MACs (designated verifier)

- **How.** Verifier k holds a key κ_k ∈ K^768 and pads; validator j holds tags τ_{jk} = ⟨κ_k, σ_j⟩ + pad. Tags follow linear operations on shares. This is the BeDOZa representation, where each share carries a MAC under every other party's key [READ BDOZ 2010/514 abstract, §3.1 "The MACs", and the Initialize step of the preprocessing]. At release j sends its share and n tags. Each validator checks with its own keys, reconstructs from the shares it accepts, and publishes dk, which anyone checks against ek. A share is attributed as bad when f+1 validators reject it.
- **Threshold.** 2f, robust against f, statistical error 1/|K| per verifier.
- **Cost.** n tags per release message: +0.6 kB (6-byte tags) at n = 100, +12 kB at n = 2000; received 0.18 MB and 26.4 MB per key. [RAN]
- **Assumptions.** None at release. Generation must deliver the tags, which needs pairwise OLE and so belongs with rung G2 (§4.3).
- **Breaks.** Quadratic traffic at n = 2000. A vote's validity becomes subjective (a validator can send a good share and one bad tag), so it cannot gate consensus votes.

### 3.4 Route B: lower the degree until list decoding suffices

- **How.** Store at D = ⌊((n − f)² − 1)/n⌋. Run Guruswami–Sudan on a random K-linear combination of the 768 rows, then KeyValid on each candidate. This is L9's decoder. [READ L9 §2.4 item 4]
- **Threshold.** D + 1 = 45 of 100 and 890 of 2000. Robust against f. Attribution is not automatic either: it needs D ≤ f (§2.1).
- **Cost.** Nothing on the wire. **Assumptions.** None.
- **Breaks.** It is a ceiling at 1.33 f, short of the honest-majority bound of 1.5 f.

### 3.5 Route P: post-quantum PVSS at generation

- **Kate–Mukherjee–Saleem–Sarkar–Sinha, 2026/813** [READ abstract, §1, §5 protocol figure, Theorem 5.1, timing table]. The dealer posts a hash commitment H(share_i, r_i) per receiver, a hash-committed padding polynomial, and after a Fiat–Shamir challenge the polynomial W = B − ch·f. A receiver checks its own point, and complains by revealing an IBE key. Reconstruction verifies shares against the hash commitments. Proven for a static adversary corrupting t < n/2 in the classical ROM with synchrony. 4,432 kB and 667 ms per dealing at 1,024 receivers.
  - This is Route F's mechanism for a single dealer who knows the polynomial. Its own text says the hash-based transcripts are not aggregatable, and that the aggregatable variant uses Pedersen commitments and is not post-quantum sound [READ §1.1, abstract].
  - A dealer-free key is a combination of at least f+1 dealings. Opening a share would mean opening one sub-share per dealer. As a per-key dealing layer it costs 14.7 MB (n = 100) to 5.8 GB (n = 2000) per shared field element. [RAN]
- **Gentry–Halevi–Lyubashevsky, 2021/1397** [READ abstract, §1]. LWE encryption of shares with proofs by bulletproofs over a discrete-log group of order q. Secrecy is post-quantum; soundness is not. Its own figures are a dealer message under 300 kB and about 40 s of dealer time for 1,000 members; 2026/813 measures it at 251.5 MB and 2,060 s. I did not resolve the discrepancy.
- **Abdolmaleki et al., 2025/901** [READ abstract only]. Fully lattice-based non-interactive PVSS from vector commitments, linear encryption and proofs of smallness. I found no concrete sizes in the text by search.
- **Lattice Bingo, 2026/2432** [READ abstract, §1, Table 1, open problems]. Packed asynchronous VSS with privacy threshold 1/3 − ε and reconstruction 1/3 + ε, over bounded-encoder linear codes, not Reed–Solomon, under the PowerBASIS assumption with a CRS of size O(k²). Its thresholds point the wrong way for this problem, and its shares are not Shamir shares over GF(3329).
- **Where PVSS fits.** Once per epoch, not per key: resharing unreleased keys to a new validator set, where a validator acts as a dealer who knows the polynomial it deals. [INFERRED]

### 3.6 Routes L, H, S, and blame at release

- **L, lattice commitments with proofs of short opening.** Shares are uniform, so a commitment needs a decomposition and a proof per share. The smallest proof of a basic lattice relation in LNP22 is about 14 kB [READ 2022/284 §1.2]. One per share is at least 1.4 MB received per key at n = 100 and 28 MB at n = 2000. [RAN]
- **H, hash commitments computed inside the MPC.** A 1,200-byte share is 9 Keccak-f permutations at 38,400 AND gates each [READ via L9 §3.2, from 2026/2220 Table 2]: 345,600 AND gates per share, 5,400 times the 6,400 squarings of key generation at n = 100. [RAN]
- **S, a succinct proof per validator per epoch** that its committed leaves have the anchored fingerprint. It replaces Route F's per-key fingerprints and dispute step with one proof: 56–187 KiB with WHIR at 128-bit security [READ 2024/1586 §1], or 58 kB with LaBRADOR for 2^20 constraints [READ 2022/1341 abstract]. Route F does not need it. [INFERRED]
- **Blame or dispute control at release.** With zero redundancy the honest set is not identifiable from the shares (§2.1), so a dispute at release needs data fixed at generation, which is Route F or M. A dispute at generation is cheap, because generation is synchronous and nothing is yet in use. [INFERRED]

## 4. Generation: where the collusion threshold is really set

Whatever the stored degree, a coalition that pools its generation views learns the key if those views determine it. [INFERRED]

### 4.1 Bounds

- Perfectly secure MPC with secrecy against t_s corruptions and correctness against t_c active ones exists iff t_c + t_s + t_r < n and t_c + 2·t_s < n [READ HLMR 2011/094 Theorem 1]. At n = 3f+1 each validator of secrecy above f costs two of active tolerance. This is L9's "pay for packing in liveness" in general form.
- With broadcast and a small error probability the bound is t < n/2 [READ HLMR §1.1, citing RB89]. Secrecy against 2f > n/2 is not possible information-theoretically. [INFERRED, standard, unread]
- Computationally, protocols for t < n(1 − ε) corruptions with abort exist and are concrete: SuperPack gives 6/ε online and 6n + 35/ε offline field elements per gate across all parties over a field of size at least 2^κ, with every ordered pair running oblivious linear evaluation (OLE: two parties obtain additive shares of the product of their inputs) and its vector form [READ 2023/307 abstract, Theorem 1, §2]. It reconstructs with all n parties, so one silent party stops it.

### 4.2 Rungs

Costs per validator per key, unpacked [RAN `thresholds_costs.py` §5].

| rung | colluders needed to decrypt silently | n = 100 | n = 2000 | assumptions | liveness of generation |
|---|---|---|---|---|---|
| G0: L9, degree f | f+1 (34; 667) | 103–257 kB | 104–260 kB | none | guaranteed against f |
| G1: honest majority with abort, degree t_g | t_g+1, up to ⌊(n−1)/2⌋+1 (50; 1000) | 122–304 kB | 124–311 kB | none (statistical) | against n − 2t_g − 1 silent per attempt; identify and retry |
| G2: 2f-private squaring | 2f+1 (67; 1333) | 0.38–1.9 MB | 0.39–2.0 MB | oblivious transfer (lattice base OT, hash, optionally LPN) | identify and retry |

- The lower figure in G0 and G1 uses L9's factor 2 for active security. The higher uses the small-field rule of the cited verification: δ randomised circuits with (|F|/3)^δ ≥ 2^σ, cost δ+1 times semi-honest [READ CGH+18 2018/570 §1.2]. For F = GF(3329) and σ = 40 that is δ = 4, factor 5; for σ = 128 it is δ = 13. **L9's factor 2 understates the cost of that particular check for a 12-bit field.** [INFERRED]
- G1 is the L9 protocol run at a higher degree: CGH+18 is secure with abort for any honest majority [READ abstract]. A degree-2t_g opening needs 2t_g+1 responders. Silence is attributable under synchrony, so each stall costs the adversary a validator. [INFERRED]
- In every rung the stored sharing is [s]_{2f}, and e must be raised to 2f with it before t̂ is opened (§2.3, V2).

### 4.3 G2: a 2f-private generation (sketch)

[INFERRED throughout; RAN `g2_squaring.py` for the algebra only; no proof, no implementation]

1. *Pairwise setup, per epoch.* Every pair of validators sets up correlated oblivious transfer (post-quantum base OTs, then OT extension or silent OT) and a PRF key for zero-sum masks.
2. *Dealing.* Each validator i deals [x_i]_{2f} with dealer hash commitments. A Vandermonde or hyper-invertible matrix M extracts n − 2f = f+1 sharings [x^(k)]_{2f} per n dealings. Any f+1 honest columns of M are invertible, so the outputs are uniform given 2f dealers' inputs. [RAN: all minors invertible for f ≤ 4]
3. *Squaring.* Each pair (i, j) obtains additive shares a_ij + a_ji = x_i·x_j with one OLE per batch. Party i publishes w_i^(k) = M_ki²·x_i² + Σ_j 2·M_ki·M_kj·a_ij plus a zero-sum mask. Σ_i w_i^(k) = (x^(k))². The same pairwise products serve all f+1 outputs, so the cost is (n−1)/(f+1) ≈ 3 OLEs per squaring per validator at every n. [RAN: "sums equal squares and bits are bits: True"]
4. *Bits, CBD, public key.* As in L9, on degree-2f shares, all local. t̂ is opened from the n values Â·ŝ_j + ê_j, which is safe by §2.3 V1; if all n are consistent with degree 2f they are correct, otherwise the dealer-anchored dispute of Route F applies.
5. *Checks.* A second, unopened product [r·x]·[x] per bit and one opened random combination that must be zero, as in CGH+18, repeated for the small field.
6. *Identification by burning.* Key generation has no private inputs. A batch that fails a check is discarded and can be opened completely. If every party's randomness and every pairwise transcript were committed and signed, finding the first deviation is a public computation. The cheater is removed and the batch re-run. A selective-failure deviation therefore leaks only about a batch that is thrown away, or succeeds with probability about 1/3329 per attempt at the price of a validator.

Cost [RAN]: about 2.9–3.0 dealt elements and 2.9–3.0 OLEs per bit per validator. With 12 correlated OTs and 18 B of correction per OLE over GF(3329) that is 0.38 MB per key passively and 1.9 MB with a factor 5, and 0.22–1.15 million correlated OTs per key per validator. SuperPack's accounting with 16-byte elements gives 0.62–0.75 MB, the same order.

Caveats:
- Ring-LPN correlation generators need the ring to split into N linear factors, with p ≡ 1 mod 2N for power-of-two N [READ 2022/1035 §1 and §3.2 "Choice of the Polynomial F"]. For p = 3329 that caps N at 128, so that construction does not give OLE over GF(3329) directly. The estimate above uses OT-based multiplication instead. [INFERRED]
- Pairwise setup is n − 1 sessions per validator per epoch (1,999 at n = 2000). It is the one cost that grows with n.
- Packing inside G2 is not designed.

## 5. Recommended design

**Layers.**
1. **Timing (V6).** The share for (h, X) is released after local decision of h: in the vote extension of height h+1, verified by the application, plus an immediate gossip message.
2. **Storage.** One sharing [s]_{2f} per key. z is derived, not shared. No lower-degree copy of s is kept.
3. **Release verification.** Route F. Route D is kept as an independent decoder for unpacked keys at n ≤ 199: it needs nothing from generation and covers a failure of the commitment layer.
4. **Generation.** G2 as the target. G1 at t_g = ⌊(n−1)/2⌋ is the deployable step that needs no new assumption; G0 is what pqtr-mpc has today [READ `~/dev/pqtr/crates/pqtr-mpc/src/lib.rs`: `Params::new` sets f = (n−1)/3 and d = f + w − 1, and `release.rs` decodes with Berlekamp–Massey up to (received − threshold)/2 errors].

**Proof sketch.** Static corruption. Each step names what it rests on.

- **S1, exact key distribution.** Bits from square-and-open are exactly uniform and CBD and the linear maps are exact [READ L9 §2.3, §4.1; its `sqrt_bits.py` not re-run]. G2 changes how x² is computed, not what is opened. *Assumption: none.*
- **S2, generation privacy against c colluders.** G0 and G1: every opened value is a square, a masked value or t̂, and every sharing has privacy at least t_g [READ L9 §4.1 for t_g = f; INFERRED for larger t_g, where only the degree changes], so the view is simulatable from ek for c ≤ t_g. *Information-theoretic.* G2: the pairwise product shares are simulatable by OLE security, the published w_i by the zero-sum masks, the extracted x^(k) are uniform by the minor property, and failed batches are independent of kept ones. *Assumptions: OT (MLWE for base OTs, a correlation-robust hash or LPN for extension), a PRF. This step is not proved.*
- **S3, the stored sharing hides s from 2f.** Shamir at degree 2f; e raised to 2f before t̂ is opened (§2.3). *None.*
- **S4, the commitment layer hides s.** Ψ_b is uniform because of the mask sharing; leaves are hashes of high-entropy inputs. *ROM.*
- **S5, share soundness (V2).** Honest fingerprints determine Ψ_b; a committed value different from the true share passes with probability 1/|K|. *(Multi-)collision resistance; a challenge unpredictable at commitment time; at most f Byzantine.*
- **S6, robust release (V3).** At most f validators fail to open, 2f+1 honest shares verify and interpolate. KeyValid's uniqueness (2^−5423 [READ L9 §2.4]) makes the result checkable by anyone. *None beyond S5.*
- **S7, slot secrecy.** Reduction to ML-KEM as in L9 §4.1: guess the challenge slot, embed ek*, hand the adversary 2f uniform shares and a uniform Ψ, answer releases of other slots honestly. *MLWE through ML-KEM IND-CPA, IND-CCA for non-malleability; loss factor the number of slots.*
- **S8, certificate-bound release (V6).** A coalition of c ≤ 2f needs 2f+1−c honest shares; an honest validator releases only after deciding. With c ≤ f agreement makes X the decided outcome. With f < c ≤ 2f a certificate for X exists, and a different final outcome implies equivocation by at least f+1 signers. *BFT agreement and accountable safety of the chain; not proved here.*

**Not covered:** adaptive corruption, asynchronous generation, weighted stake, validator-set change, and a written dispute protocol.

## 6. Can the 2f privacy threshold coexist with packing?

Not exactly. [INFERRED; RAN `thresholds_costs.py` §3]

- A packed sharing of ℓ secrets at degree D hides them from D − ℓ + 1 parties and is reconstructed by D + 1 [READ L9 §2.1, citing TurboPack §2.1]. Release must succeed with the 2f+1 honest shares, so D ≤ 2f. Packing therefore costs ℓ − 1 in the "learn nothing" bound, or ℓ − 1 in release liveness. There is no third place to pay at n = 3f+1.

| n | ℓ | learn nothing ≤ | partial from | full key at | f+1 | ⌊n/2⌋+1 | share |
|---|---|---|---|---|---|---|---|
| 100 | 1 | 66 | 67 | 67 | 34 | 51 | 1,200 B |
| 100 | 4 | 63 | 64 | 67 | 34 | 51 | 300 B |
| 100 | 12 | 55 | 56 | 67 | 34 | 51 | 100.5 B |
| 2000 | 100 | 1,233 | 1,234 | 1,333 | 667 | 1,001 | 13.5 B |
| 2000 | 223 | 1,110 | 1,111 | 1,333 | 667 | 1,001 | 7.5 B |
| 2000 | 333 | 1,000 | 1,001 | 1,333 | 667 | 1,001 | 6.0 B |

- Coalitions between the two bounds learn (c − (2f−ℓ+1))/ℓ of the key's linear relations per block. On L9's estimate a leaked fraction of 1/12 leaves about 149 bits of quantum Core-SVP and 1/3 leaves 101 [READ L9 §4.2 table]. Practical decryption stays within about 2ℓ/3 of 2f+1.
- With ℓ = 12 at n = 100 and ℓ = 223 at n = 2000 the "learn nothing" bound (55; 1,110) is above both the safety bound and the honest-majority bound.
- Packing at generation has its own constraint. In G0 and G1 it is L9's C2. For G2 it is open.
- Route D does not survive packing; Route F does (§3.1, §3.2).

## 7. What carries over

**C1 (dealt perturbation, ROHIBE key, Shamir-mod-q release).**
- C1 already reconstructs at t = 67 of 100 and already releases after finality [READ L1 attack §4.2]. Its stated gap is robustness: 16 bad shares without share verification [READ L1 attack "What C1 does not achieve"].
- Route D carries over to the Rel message. The combined key validates itself (F_id·z̄ = t and ‖z̄‖ ≤ B [READ L1 attack §4.2 step 7]). The syndrome gives z̄ modulo a subspace of dimension r ≤ 33. The exact relation F_id·z̄ = t supplies 2,048 linear equations and fixes every direction of V outside ker F_id; the rest is a short-vector search of rank at most 33. [INFERRED, not run]
- Route D does not carry over to the Pre message. w_id has no validity relation and stays at 16 errors, so liveness of the w agreement is unchanged. [INFERRED]
- Route F does not carry over. The released value [p0]_i + [S′]_i·c0 mixes a one-time share with the long-term key share under a coefficient c0 fixed only at release. A hash commitment does not follow that combination, and a public linear fingerprint of the long-term share under a c0-dependent challenge would have to be anchored afresh per identity. That needs a linearly homomorphic commitment, which is L1's 70 kB per share estimate [READ L1 attack §5 item 8]. [INFERRED]
- The generation finding applies in the other direction: C1's DKG and dealing are verifiable sharings at degree t − 1 = 66 with per-dealer shortness proofs, so its secrecy against 66 colluders does not depend on an honest-majority multiplication. [INFERRED from L1 attack §4.2, §4.4 H1]

**Construction A (per-validator keys, sender-side Shamir).**
- The sender chooses the threshold, so t = 2f+1 is available today. Keys are generated locally, so there is no generation collusion surface. A released seed is checked by regenerating the key pair against the committed ek [READ OUTLINE Construction A steps 3–4]. V2, V3 and V4 hold at d = 2f with no new machinery. The price is the O(n) ciphertext: 108.8 kB at n = 100 and 2.18 MB at n = 2000. [RAN]
- Two things do carry over. The timing rule: seeds in the finalising precommit are exposed exactly as in §1.3. And sender consistency: derive the Shamir coefficients and encapsulation randomness from K and recheck the whole ciphertext after reconstruction, so every subset of valid seeds yields the same result or ⊥. [INFERRED]
- L3's finding stands: colluders in A exchange per-ciphertext shares, which are not evidence [READ L3 §1 Attack 1]. A higher threshold raises the number of colluders needed; it does not make their collusion detectable.

## 8. The cold question

> "With your design, can 2f colluding validators decrypt a slot before it finalizes, and can f malicious validators stop an honest release?"

**Can 2f colluders decrypt early?**
- With layers 1–3 and generation G2: no, under MLWE, oblivious transfer and a random-oracle hash, with the generation argument unproved. They hold 2f points of a degree-2f sharing and a generation view that is simulatable from ek. They need one honest share, and an honest validator releases only after it has decided the block. If the colluders are also Byzantine in consensus they can make one honest validator decide X by signing a commit certificate for it. Then they decrypt, but a certificate for X exists in honest hands, and finalising anything else at that height is equivocation by at least f+1 of them.
- With generation G1: 2f colluders decrypt as soon as ⌊(n−1)/2⌋+1 of them pooled generation views (50 of 100; 1,000 of 2,000).
- With generation G0, which is what exists today: f+1 of them suffice (34; 667), whatever the stored degree.
- With the share in the finalising precommit: f Byzantine validators suffice at any threshold up to 3f (§1.3).

**Can f malicious validators stop an honest release?**
- No. With Route F a malicious validator can only fail to open, which makes its share an erasure; the 2f+1 honest shares verify and interpolate, and a block at h+1 cannot commit without 2f+1 valid shares for the slots of h. With Route D (n ≤ 199, unpacked) the key is recovered from 33 arbitrary wrong shares in seconds, without attribution.
- They can delay *generation*: one batch per identified and removed validator in G1 and G2, not at all in G0. They can force the dispute path of Route F for a key, again once per identified validator.

## 9. Open problems

1. **Prove G2**, or replace it: a 2f-private, f-robust-by-retry generation of exact ML-KEM keys with O(1) OLEs per bit per validator. Write the burn-and-audit identification and show that selective failure leaks only about discarded batches. Find an OLE source over GF(3329) cheaper than twelve correlated OTs.
2. **Pairwise setup at n = 2000.** Two million pairwise sessions per epoch. Is there a 2f-private multiplication with o(n) setup per validator and no committee?
3. **A worst-case bound for syndrome-plus-hint decoding with slack.** With D = 2f − c, generic errors of rank ≥ f/c are located by the syndrome and errors of rank ≤ r_max are solved by the lattice step. Is there an error matrix that defeats both for c ≈ f/r_max?
4. **Attribution without commitments.** §2.1 shows it is impossible at d = 2f from shares and dk alone. Is there a cheaper anchor than Route F's dealer commitments?
5. **Route F's dispute protocol** for hyper-invertible extraction, with complaints and its cost when f validators dispute every key once.
6. **Adaptive security** of the commitment layer: a validator corrupted after posting R_j must be simulated. μ gives the simulator room; unchecked.
7. **Resharing to a new validator set at degree 2f** with verification. One-dealer PVSS (2026/813 or GHL-style) fits here; cost and thresholds at degree 2f are outside 2026/813's stated t < n/2.
8. **Packed G2**, and whether Route D can be saved under packing by using the syndrome to recover the error locations rather than only the error space.
9. **Other consensus protocols.** The exposure of §1.3 is shown for Tendermint. The vote and lock rules of HotStuff-family protocols and of Solana need the same check before any share is attached to a vote.
10. **QROM** treatment of the commit-then-challenge step.

## 10. What I did not read

- **Read in part only.**
  - 2026/813: abstract, §1, §5 protocol figure, Theorem 5.1 statement, timing table. Not its proofs, not the IBE instantiation, not §6–7.
  - 2021/1397: abstract and §1. 2025/901: abstract. 2026/2432: abstract, §1, Table 1, open problems; not the PowerBASIS commitment.
  - 2023/307 (SuperPack): abstract, §1, Theorem 1, start of §2. 2018/570 (CGH+18): abstract and the §1.2 paragraph on small fields. 2011/094 (HLMR): abstract, §1, Theorem 1 statement.
  - 2010/514 (BDOZ): abstract and the lines defining the representation and Initialize. 2022/1035: abstract and the passages on splitting moduli.
  - 2002/134, 2019/1015, 2022/1389: abstracts and the definitions of dual and high thresholds. 2023/536 (Shoup–Smart): abstract only, not used.
  - 2020/292: the hint taxonomy and Definition 22. 2022/284: the sizes in §1.2. 2022/1341 and 2024/1586: abstract and introduction figures.
  - arXiv:1807.04938: Algorithm 1, the variable descriptions, Lemmas 1–2. CometBFT spec: the ExtendVote and VerifyVoteExtension sections of `spec/abci/abci++_methods.md`, fetched from GitHub.
  - pqtr-mpc: `lib.rs`, `release.rs`, `sharing.rs`. Not `bits.rs`, `ext.rs`, `beacon.rs`, and nothing of the active-security work in progress.
- **Not read at all; used from memory or through another lane.**
  - Guruswami–Sudan (the agreement² > n·D condition). Metzner–Kapturowski, Roth–Vontobel, Bleichenbacher–Kiayias–Yung and the interleaved-code literature beyond two search snippets.
  - Ishai–Kushilevitz–Lindell–Petrank and Katz on combining privacy with guaranteed output; Rabin–Ben-Or; Fitzi–Hirt–Maurer. Robust secret sharing (Cheraghchi 2015/951 and successors), which is the classical name for V2+V3.
  - Le Mans, Turbospeedz, MASCOT, Overdrive (2017/1230) and TopGear (2019/035) (the last two extracted, not read); Wolverine 2020/925; any silent-OT paper; small-field correlation generators. The OT and OLE costs in §4.3 are my own accounting.
  - BBCG+19 distributed zero-knowledge; Beerliová-Trubíniová–Hirt; Damgård–Nielsen.
  - Wu 2026/2273 (through L3 only). L6's spec and audit (through L9 and L1 only). 2025/1946 (abstract only, not used). 2026/1100 (title only).
  - Any identifiable-abort protocol for dishonest majority.
- **Not run.** BKZ beyond LLL. Route D on the real NTT-domain module matrix, on packed shares, and on C1. Route F end to end. G2 beyond the algebra of one squaring. Any lattice estimator: the block sizes in §3.1 come from a formula whose small-block constants I hold from memory, and the one point I could test (r = 83) it got wrong.
- **Searches.** Two Kagi queries, on interleaved-code decoding and on reconstruction beyond the unique radius with side information. Two documents fetched from the web: the Tendermint paper from arXiv and the CometBFT spec from GitHub.

## Appendix: files

Everything is under `<scratch>`.

| file | what it shows |
|---|---|
| `scripts/decode_hints.py`, `decode_hints_n100.out`, `decode_hints_large.out`, `decode_hints_limit.out` | Route D at n = 100 (5 patterns × 3 seeds), n = 151, 199 (success), n = 250, 301 (LLL fails); the framing attack of §2.1. `decode_hints_limit.out` ends with a PARI stack overflow on the last, largest run. |
| `scripts/tendermint_exposure.py`, `.out` | the execution of §1.3, guards checked against Algorithm 1 |
| `scripts/leak_check.py`, `.out` | §2.3 |
| `scripts/fingerprint_check.py`, `.out` | the four behaviours of Route F |
| `scripts/g2_squaring.py`, `.out` | the algebra of the G2 squaring step |
| `scripts/thresholds_costs.py`, `.out` | every number in §2.2, §3, §4, §6 |
| `src/` | text extractions of the papers read (from the local ePrint mirror) |
| `web/` | the Tendermint paper and the CometBFT ABCI++ method spec |
| `search/` | the two Kagi result lists |
