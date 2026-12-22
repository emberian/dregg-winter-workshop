# C1 v2 (threshold identity-based release, t = f+1) in Isabelle/CryptHOL

2026-12-21. Lane `isa-c1`. Nothing is committed.

Theories:
- `isabelle/c1/` (session `C1_Release`, six files);
- `isabelle/lattice/Lattice_Sampling.thy` (my additions to the lattice session that the TSKE lane created).

Model followed: `pqtr/docs/c1/v2/spec.md` and `theorem.md` as revised after the cold audit (Prep committee 2f+1, a pool only with ≥ f+1 qualified dealers, ω when the validator holds both the decision and the pool).

## Build status: read this first

**Not everything below has been checked by Isabelle.** The build host was saturated (load 75 to 157, three build slots, waits of 15 to 45 minutes per build), so I got one complete run of the session and it failed in four places. The fixes are written and a rebuild has been queued since 22:14 EST; at 23:20 EST it had waited over an hour for a slot and had not started. I stopped there (token budget); the build is still queued and will run and exit on its own.

Last complete run, build 3 (22:08 to 22:13 EST, `the lane directory, build-3.log`), session `C1_Release` FAILED:

| Theory | Result in build 3 | Since then |
|---|---|---|
| `C1_Algebra` | **checked, all proofs** | unchanged |
| `C1_Pool` | **checked, all proofs** | unchanged |
| `C1_Quorum` | one proof failed (`honest_is_certified`, line 84); no other error reported | proof rewritten; not rebuilt |
| `C1_Shamir_Sim` | one proof failed (the `recon` identity inside `shamir_share_simulated`, line 154); no other error reported, in particular none in `pool_view_from_aggregates` | one-word fix (`simp only`); not rebuilt |
| `lattice/Lattice_Sampling` | a lemma statement did not parse (ambiguous `bind`), so the theory stopped at line 25 | statements rewritten with `bind_spmf`; **never checked** |
| `C1_Hybrid` | not reached (imports `Lattice_Sampling`) | **never checked** |
| `C1_Instances` | not reached | **never checked** |
| `lattice/Lattice_Assumptions` (TSKE lane's) | `Undefined fact: "measure_pmf.finite_measure_subadditive"` at line 215 | theirs to fix; `C1_Release` cannot be green before it is |

So: items 1 and 2b are machine-checked. Items 4 and 2a are machine-checked except for one proof each, whose fix is unbuilt. **Everything in §5 (the closeness calculus, the order change, the n-round lift, the game-level bound, `conv_from_G4`) and both locale instances are written but unchecked**; treat them as a draft until `build-4.log` (or a later build) says otherwise. The queued build is `timeout 3h` under `swarm-slot --lane isa-c1`, PID file `the lane directory, build.pid`, log `the lane directory, build-4.log`.

In this report "proved" in §1 and §3 means checked in build 3. In §2 and §4 it means checked except for the one proof named above. In §5 it means written.


## 0. What is stated and how far it is checked

| Brief item | Content | Where |
|---|---|---|
| 1. Algebra | Proved: Decomp bounds, the key relation with the first block recovered, the invariant F_id·z̄ = t − Δw, VerParity and its kernel shift, Attack 3 (two releases on one pool give the trapdoor), the audit's P0-1 attack (a pool of known masks gives s), the (⋆) relation and the kernel vector of Theorem 2, the decryption noise term | `C1_Algebra.thy` |
| 4. Quorum facts | Proved: at degree f, 2f+1 agreements certify the honest polynomial (mpk, w, key), liveness, uniqueness without any honesty assumption, attribution; at degree 2f, f corrupt validators obtain a second certificate with any constant term (Attack 1); quorum intersection | `C1_Quorum.thy` |
| 2b. Pool state machine | Proved over any consensus satisfying `bft` of `coupling/Consensus_Coupling.thy`: one identity per pool, one release per pool, nothing for an undecided identity, the challenge identity sealed forever after a conflicting decision, a decided height finds its pool intact, an honest qualified dealer in every pool (Lemma P), two W-certificates on one pool need f+1 equivocators | `C1_Pool.thy` |
| 2a. Shamir simulation through vk, ω, ζ | Proved, exact: the adversary's whole view of a pool is a function of four fresh sharings of the aggregates (s′+a·s, w, z1, z3) and of uniform values; a fresh sharing is a function of its secret and d uniform shares | `C1_Shamir_Sim.thy` |
| 5. Hybrid skeleton | **Partly, and unchecked.** Written: Hyb3 → Hyb4 (the order change) for one release and for any number of adaptive releases, with the statistical lemmas as named assumptions with explicit ε. Not done: the Hint-RLWE reduction (Hyb5), the RLWE step for the challenge (Hyb6), the guess of id* and the NTRU hop (Hyb3). The games for these exist; the reductions are not written | `C1_Hybrid.thy`, `lattice/` |
| 3. G-CONS | **Not done.** | — |

Every locale has an instance written (`C1_Instances.thy`, unchecked): the pool machine over the Tendermint model of `coupling/` for every f, and the release oracle over any finite commutative ring with uniform laws (errors 0).

## 1. The algebra (`C1_Algebra.thy`)

Over an arbitrary commutative ring, with b = β − (a·s + s′), w = p0 + a·p1 + h·p3, release (p0 + s′·c0, p1 + s·c0, p3).

- `decomp_recompose`, `decomp1_bound`, `decomp0_bound`, `decomp0_tie` (integers, centred representatives): β·c0 + c1 = c; 2·|c1| ≤ β; |c0| ≤ ⌈(q−1)/(2β)⌉ when 2·|c| ≤ q−1; ties round away from zero. The ceiling is written `(q − 1 + (2β − 1)) div (2β)`.
- `key_relation`: if β·c0 + c1 = t − w then F_id·(z0 + c1, z1, c0, z3) = t.
- `first_block_recovered`: t − a·z1 − b·c0 − h·z3 = z0 + c1. This is why (z1, z3) suffice on the wire.
- `crucial_invariant`: if Decomp was applied to t − (w + Δw), then F_id·z̄ = t − Δw for the honest-shaped key, and the recovered first block is off by Δw.
- `ver_parity`, `ver_parity_kernel_shift`: the parity equation holds for honest shares, and a share shifted by (−a·δ, δ, 0) also passes. VerParity is not a robustness check (v1 P0-3).
- `two_releases_leak`, `two_releases_give_trapdoor` (Attack 3): two releases on one pool with high parts c0, c0′ differ by (s′, s)·(c0 − c0′); when c0 − c0′ is a unit, both s and s′ are recovered. This is the formal reason for the one-release rule.
- `known_pool_gives_trapdoor` (cold audit P0-1): if the adversary knows the mask p1, one release gives s when c0 is a unit, and s′ follows from b.
- `star_relation`, `two_openings_kernel` (Theorem 2): z0 + a·z1 + (b − β)·c0 = p0 + a·p1, and two openings with c0 ≠ c0′ give a nonzero kernel vector of [1 | a | b − β].
- `dec_noise`: for a key with F_id·z̄ = t, v − (u0·z1 + u1·c0 + u2·z3) = m + (r·z0 + e′ − e0·z1 − e1·c0 − e2·z3).
- `preimage_target_from_hints`: the preimage target of Hyb4 computed from the Hint-RLWE hints and public values equals the target computed from the masks. This is the identity the Hyb5 reduction needs.

Not in the model: norms (shortness of the key), rounding and bit-dropping of the ciphertext, the rounding-mean correction of spec §10.

## 2. The quorum facts (`C1_Quorum.thy`)

Polynomials over any field; validator i has point α i; S is the set of validators heard, C the corrupt set.

- `certified_is_honest`: if at most f of S are corrupt, honest values lie on P_h of degree ≤ f, and P of degree ≤ f agrees with ≥ 2f+1 received values, then P = P_h.
- `honest_is_certified`, `honest_count`: once 2f+1 honest validators are heard, P_h has 2f+1 agreements; with n ≥ 3f+1 and ≤ f corrupt there are 2f+1 honest.
- `certificate_unique`: among at most 3f+1 points, at most one polynomial of degree ≤ f has 2f+1 agreements. No honesty assumption.
- `off_polynomial_is_corrupt`: a received value off the certified polynomial comes from C.
- `steering_polynomial`, `degree_2f_second_certificate` (Attack 1 on v1): at degree 2f, for f ≥ 1, any f+1 honest validators and any target w′, the f corrupt validators can announce values such that a polynomial ≠ P_h with constant term w′ has 2f+1 agreements, while every honest value is unchanged.
- `quorum_intersection`.

Not in the model: the decoder (Berlekamp–Welch or Gao). The theorems say which polynomial a correct decoder may accept; they do not say the code finds it.

## 3. The pool state machine (`C1_Pool.thy`)

Locale `c1_pool` extends `bft` (3f+1 parties, at most f corrupted adaptively, agreement; every event scheduled by the adversary, no timing). A slot is an outcome at a height and is the key's identity. Events: consensus steps, `Deal p Q` (pool p exists with qualified set Q ⊆ committee, |Q| ≥ f+1, dealt once), `Install i p`, `Pre i s` (ω), `Rel i s S` (ζ under 2f+1 signed ω from S), and Byzantine signatures by corrupted parties. No event erases or re-locks a pool.

- `one_identity_per_validator`, `pre_and_rel_same_identity`: from the pool status alone, no consensus property.
- `honest_only_decided`: an honest ω or ζ is for a slot its sender decided, on the pool of that height.
- `two_certificates_need_equivocators`: two W-certificates on one pool for different slots share ≥ f+1 validators, all corrupted.
- `certificate_slot_unique`, `one_release_per_pool`: with ≤ f corrupted, a pool has certificates for one slot, and all honest ζ on a pool are for one slot. **These use only the corruption bound, not agreement.**
- `one_identity_per_pool`: all honest ω on a pool are for one slot. This one uses agreement.
- `undecided_sealed`, `conflicting_decision_seals`: no honest ω or ζ for a slot nobody decided; once a conflicting outcome is decided at that height, never. This is the challenge identity of G-ID-CPA-R.
- `pool_intact`, `pre_enabled`: the pool of a decided slot is absent, unused, or locked/consumed for that same slot; so ω is enabled as soon as the validator holds the decision and the pool, in either order.
- `honest_dealer_in_every_pool` (Lemma P), `committee_honest_quorum`: every existing pool has a qualified dealer that is not corrupted; f+1 committee members are not corrupted, so corrupt members cannot prevent a pool.

Limits:
- Corruption in `bft` is adaptive, so Lemma P says "at every reachable state some qualified dealer is uncorrupted", not "one fixed dealer stays honest". Under static corruption these are the same.
- The machine is not yet wrapped around the CryptHOL game the way `coupling/Coupled_Release.thy` wraps the release game. The hybrid game of §5 takes "a fresh pool and a fresh identity per release" as its definition; this theory is why that is the right definition.
- Signatures are sets of signed messages; unforgeability is the absence of any event that adds an honest signer's message without its rule.

## 4. Shamir simulation through the public linear maps (`C1_Shamir_Sim.thy`)

R_q is modelled as functions from a finite index type to a finite field with pointwise operations, which is R_q for q ≡ 1 mod 2d through the NTT. **That isomorphism is not proved.** Sharing is `shamir_share` of `threshold_mlkem/Shamir.thy`.

- `shamir_eval_add`, `shamir_eval_scale`: sharings add, and multiplying by a public ring element sends a sharing of s to a sharing of c·s.
- `shamir_share_simulated`: for any d distinct nonzero points (the adversary's, padded to exactly d), a sharing equals `recon` applied to the secret and d uniform shares. This is the corrected "virtual set C′".
- `pool_view_from_aggregates` (Hyb2, exact): for independent sharings of s′, s, p0, p1, p3 and any public a, h, c0, the tuple
  (the adversary's five private shares; all vk_i; all ω_i; all ζ_i = (z0_i, z1_i, z3_i))
  has the same distribution as a function of four fresh sharings of s′ + a·s, p0 + a·p1 + h·p3, p1 + s·c0, p3 and of uniform values for the adversary's shares of s.
- `pool_view_depends_on_aggregates`: two secret tuples with the same four aggregates give the same view.

Consequences worth stating in the paper:
- z0_i is determined by the rest (VerParity), so the "full" wire format leaks nothing beyond the compact one.
- The statement holds for every c0, so it holds for c0 = Decomp0(t − w).

## 5. The hybrid skeleton (`C1_Hybrid.thy`, `lattice/`)

### 5.1 Assumption structure (as the survey `lattice-formalizations.md` §3 asks)

- **Shared with TSKE**, in `lattice/Lattice_Assumptions.thy` (created by the TSKE lane; I use it unchanged): `close`, `rho`, `dgauss`, `dgauss_vec`, `eta_Z` in standard-deviation units; the games `mlwe` (A1) and `hint_rlwe` (A4); locale `lattice_facts` with the closed propositions G1, G4, G5.
- **Added by me**, in `lattice/Lattice_Sampling.thy`, same session:
  - the calculus of `close`: `close_trans`, `close_bind_post`, `close_map`, `close_bind_pre`, and `uniform_shift`;
  - A2 decisional NTRU: `ntru_adv` is 2026/021 Def. 1; `ntru_adv_on` takes the acceptance set of the key generator; `trapdoor_ntru_adv` compares the public part of an abstract trapdoor generator with uniform. Hyb3 should use the last one, or carry the factor 1/Pr[quality check passes];
  - A3 Module-SIS in Hermite normal form (`msis_game`), with the norm as a parameter;
  - locale `preimage_sampler`: SamplePre as an abstract algorithm with specification `G6_sample_pre` and error ε_smp. It is the preimage-sampleable-function property: a preimage of law D×D with its image is ε_smp-close to a uniform target with a sampled preimage. Regularity (G2) is folded in; the theory text names the Lean theorems to compare against.
- `Lattice_Sampling` is listed in the `Lattice_Assumptions` session in `ROOT` (one line added to that session's theory list, after cold audit 3 pointed out that `C1_Hybrid` imports it). If `Lattice_Sampling` fails, the TSKE session's parent import fails with it; its status is in the build section above.
- **V3S** is an ideal functionality in the game: the corrupt dealers' secrets are adversary inputs, the honest fresh parts have fixed laws. The step from the real V3S (ENP24 Lemma 1, the exact conditional law, survey G7) to these laws is not formalized.
- `lattice_facts.conv_from_G4`: for laws that are images of Gaussians on ℤⁿ under an additive map, the convolution assumption of §5.2 with ε_conv = 8ε follows from G4. So that assumption is not an extra one for Gaussian laws.

### 5.2 What is written (unchecked, see the build status)

Locale `c1_core` = `preimage_sampler` + laws D_1 (hint mask, width σ̃_p), D_x (identity block, σ′_{p′}), D_p (mask, σ′_p) + assumption `conv`: D_1 + D_x is ε_conv-close to D_p.

- `masks_close`, `release_close` (the order change, one release): for a generated (h, T) and any known parts,
  "masks p0, p1 ← D_p, p3 ← D_x; syndrome derived" is (2·ε_conv + ε_smp)-close to
  "hint masks y0, y1 ← D_1, x1 ← D_x; syndrome t − u for a uniform u; (x, p3) ← SamplePre with target t − u − (known + y0 + a·(y1 + x1)); masks y0 + x, y1 + x1".
- `rounds_close`: if every answer of one oracle is ε-close to the other's, n adaptive rounds are n·ε-close.
- `rounds_hyb4`, `core_hyb4`: for every adversary and every n,
  |Pr[Hyb3 = 1] − Pr[Hyb4 = 1]| ≤ n·(2·ε_conv + ε_smp),
  where the game samples a, t, h* uniformly, lets the adversary name the corrupt dealers' parts of (s, s′), samples the honest parts, hands over b and a challenge (any function of a, b, h*, t), and runs n release rounds.

theorem.md counts 12ε per release. Here the count is 2·ε_conv + ε_smp, which has one more ε_conv than theorem.md's sketch; see finding 1.

### 5.3 Shape of the model, and what it costs

- The adversary of the release phase is a round machine (`rounds`): a state, a function producing the next query, a function absorbing the answer, n rounds. It is not a CryptHOL `gpv`. I chose this because the n·ε lift and the later lazy-to-list step are plain inductions on n there; for `gpv` they need a fixpoint induction I could not develop blind. Any adversary with at most n release queries can be put in this form, but that conversion is not proved.
- Each round uses a fresh pool and a fresh trapdoored identity, and the adversary sees h in the answer, after naming the known parts. Queries to H_id for identities that are never released are not modelled; in the post-Hyb3 world the adversary can sample them itself.
- The challenge is given before the first release. That makes the adversary stronger than in G-ID-CPA-R, where it comes at a time of its choice.

### 5.4 What remains for Theorem 1

1. **Hyb5.** Show that `core_game rel_sim …` equals `hint_rlwe.game True` run with an explicit reduction (m = 1, hints popped from the list in order), and that the `False` game has b uniform. Needs: the lazy-to-list step for `rounds` (induction on n), resampling u from the fibre of c0 (u uniform is "c0 from the challenge law, then u uniform with that high part"), `preimage_target_from_hints`, and the unit-vector plumbing.
2. **Hyb6.** `mlwe` with k = 1, m = 4 on (a, b, h*, t); then the one-time pad on v.
3. **Hyb3.** The guess of id* (factor Q_id) and the NTRU hop with `trapdoor_ntru_adv`.
4. **Hyb1.** V3S extraction and the Gaussian splitting (G7).
5. The share-level game, by composing `pool_view_from_aggregates` with the aggregate game.
6. FO and AEAD on top.

### 5.5 ePrint 2026/2180 (Düzlü, Gargava, Tairi) and `lattice_facts`

Read: abstract, §2.2 (normalization), Lemma 2.2, Lemma 3.4, the formalization paragraph (about 120 of 3,568 lines of the paperbin text). Not read: the proofs, the Lean code.

- Its main theorems bound the smoothing parameter of the kernel of a matrix with discrete Gaussian entries. **They do not give a cleaner or tighter form of G1 or G5** (those are about ℤⁿ), and they do not apply to C1's identity block [1 | h] (h is f/g; regularity there comes from the trapdoor's Gram–Schmidt norm).
- **It does give a second form of G4** [INFERRED from the statement of Lemma 3.4, unchecked]. Lemma 3.4 is the Gaussian pushforward (GMPW20 Thm 3.1): if the least singular value of the input parameter is ≥ η_ε(ker X), then X·D is within ε/(1 − ε) of the pushed-forward Gaussian. The sum of two independent Gaussians is X = (I I), with kernel √2·ℤⁿ. In our units: error ε/(1 − ε) ≤ 2ε instead of 8ε, under min(σ0, σ1) ≥ √2·η_ε(ℤⁿ) instead of G4's harmonic condition. For C1 that would replace condition (C3) by min(σ̃_p, σ′_{p′}) ≥ √2·η and cut the per-release convolution cost fourfold; whether the v2 parameters meet the stronger condition I did not check.
- The paper is π-normalized; its widths are ours times √(2π).
- The paper says its Sections 3 to 5 and 6.1 are formalized in Lean 4 with no added axioms. If Lemma 3.4 is proved there and not imported, the survey's "linear-image theorem: not formalized anywhere" is out of date. This is the `geometric-gaussian-lhl` repository the survey saw only by README.
- Done: a citation with this reading in the text of `lattice/Lattice_Sampling.thy`. Not done: no proposition was added to `lattice_facts` (the TSKE lane's file); adding "G4′" there is a two-line change once someone has checked the hypothesis against the paper.

## 6. Findings for the specification and the theorem

1. **theorem.md Hyb5 hands p1 to Hint-RLWE at width σ′_p, but the Hint-RLWE game has one mask width.** theorem.md splits only p0 = p̃0 + x and uses (p̃0 + c·s′, p1 + c·s) as the hint. 2026/021 Def. 11 as the survey states it, and `hint_rlwe`, draw both mask coordinates from one law D_1. Two repairs: split p1 as well (what I did: one more ε_conv per release, and z1 = hint + x1), or state Hint-RLWE with a law per coordinate and check that KLSS23/ENP24 cover it. Condition (C4) already uses σ̃_p, the smaller width, so the first repair changes no parameter. [INFERRED from the two statements; I did not read 2026/021 Def. 11 in the PDF.]
2. **The known parts of (s, s′) must be fixed before the adversary sees anything that depends on the honest b′ = a·s + s′.** The game lets the adversary choose them after seeing (a, t, h*), not after b. If it could choose after b′, it could set b to a multiple of a. The cold audit's P2-8 (corrupt dealers choose after the honest salts whether their dealing counts) is a choice among up to 3^f candidates for b after partial information; the game does not cover it.
3. **One release per pool does not need consensus safety.** It follows from the pool status and certificate intersection with ≤ f corrupted. Agreement is needed for the stronger "one ω-identity per pool".
4. **Attack 3 needs c0 − c0′ to be a unit** to give all of s; otherwise it gives s modulo the non-unit slots. Over the fully splitting ring a random difference is a unit except with probability about d/q.
5. The NTRU correction and the smoothing-parameter normalization flagged by the survey are in the theory text of `Lattice_Sampling.thy`; no concrete hardness is claimed anywhere.

## 7. An incident to know about

At 02:07:35Z I overwrote `isabelle/lattice/Lattice_Assumptions.thy`, which the TSKE lane had created 78 seconds earlier; my check that the file did not exist was ten minutes old. I restored it byte-for-byte from that lane's own command (its transcript `agent-a0f2d17ff0da223dd`, 02:06:17Z) about a minute later, and moved my content to `Lattice_Sampling.thy`. If the TSKE lane synced or built inside that minute it saw my version (same `close`, `mlwe`, `hint_rlwe`, `lattice_facts` up to naming; it had no `hint_mlwe` and no `projection_proof`). My `ROOT` edits touch only the `C1_Release` entry.

## 8. Not read, not checked

- Papers: none opened in this lane. Statements of 2026/021, ENP24, KLSS23 are taken from theorem.md and the survey.
- `crates/pqtr-c1`: not read. The model follows the documents and the audit, not the code.
- The equivalence of `close` with statistical distance is not proved.
- I did not run a second, cold reading of the theorem statements.

## 9. Building

```
cd the lane copy of isabelle/
SWARM_MEM_MAX=24G ~/.local/bin/swarm-slot --lane isa-c1 \
  isabelle build -v -d . -o threads=6 C1_Release
```
`C1_Release` has parent `Consensus_Release_Base` and imports theories from sessions `Consensus_Coupling` and `Lattice_Assumptions`. Logs: `the lane directory, build-*.log`.
