# TSKE: generation as coded, release after decision, and the slot KEM over a random oracle, in one theorem

22 December 2026. Lane `tske-e2e`, continuing `report-isa-tske-3.md` (the composed theorem) and `report-isa-fo.md` (Fujisaki–Okamoto and the slot KEM). Isabelle2026 + AFP 2026-12-20 on persvati. The workshop tree is not committed.

Tags: **[PROVED]** in the green build of §5. **[READ]** read at the place named. **[ARGUED]** my argument, not machine-checked. **[NOT DONE]**.

## 0. Answer

- **The join is proved** (`tske_e2e/TSKE_E2E.thy`, theorems `tske_e2e_sealed_while_undecided`, `tske_e2e_sealed_once_decided_otherwise`). The three obstacles of `report-isa-fo.md` §6 are closed: the simulated adversary ends with probability 1, its queries are counted through the simulator and the wrapper, and the key generation of the composed theorem is identified with the key generation of the slot KEM.
- **ε_k comes from the sign rule** inside the same key generation (`TSKE_E2E_Signs.key_norm_signs`: ε_k = N·ε, N the number of sign candidates, ε the detection lemma's error), and the sign rule is proved with the matrix an answer of a random oracle that the adversary may query before it settles its board (`TSKE_E2E_Grind.grinding_bound`: q·N·ε). The second statement is beside the composed game, not inside it.
- **γ is proved** for this encryption (`ct_spread_max`: γ is the largest probability of the coin distribution). **δ is reduced** to a bound for one coefficient (`tail_union`); that bound and the detection lemma stay assumptions, written in §4 as inequalities on the code's parameters.
- **"Some honest dealer"** is proved as a decomposition over the least dealer that the first stage did not corrupt (`least_dealer`, `least_dealer_adv`): a sum over the dealers, at most log2(dealers) bits. A game with every dealer's dealing in it is not built (§6.1).
- **One change to earlier theories**: in the Fujisaki–Okamoto locale decryption now takes the public key (`dec pk sk c`). The slot secret is the shared part under a public sign plus a public offset, so decryption needs public data. `FO_Transform.thy`, `TSKE_CCA.thy`, `TSKE_CCA_Release.thy` changed by that argument only; all their proofs build.
- `tske/TSKE_FO.thy` and its ROOT line are deleted. Every TSKE session builds under its own name from the shared ROOT (§5).

## 1. The theorem, in English

**Setting.** n = 3f + 1 seats, Shamir degree 2f. A slot is a value the consensus can decide; there is one key per value of `slot_list`. The slot KEM is the Fujisaki–Okamoto construction of kem.rs over one hash G: G maps (digest of the public key, message) to (session key, coins); encapsulation encrypts a uniform message under its coins; decapsulation decrypts, re-encrypts, and returns no key unless the ciphertext is reproduced. G is a random function.

**The game** (`U.rom_comp2_game True b σ 𝒫`, with real-or-random bit b).

1. G is drawn.
2. *Stage 1, generation.* One session per value. A session has public parameters (the slot matrix A, the projection matrices M, and the other dealers' contributions and posts `rest0 A M`, drawn from A and M without the honest dealer's contribution: rule R1), the honest dealer's vector (s0, e0, y) (secret, error, projection mask) and its sharing at degree 2f among the seats. The adversary's strategy σ corrupts seats one at a time, up to 2f, and aborts sessions, each up to κ times; an aborted session is run again with a fresh dealing and its randomness is handed over. Every move is a function of the public parameters and the rows of the seats corrupted so far, in all sessions. σ has no access to G.
3. *The opening.* Every session publishes the public image of every seat's row: the polynomials T(Y) = A S(Y) + E(Y) and V(Y) = hint(S, E, Y)(Y) (more than the code posts). The slot's public key is (A, t, t0, M, v0, W): t0 = A s0 + e0 and v0 = hint M s0 e0 y are the honest dealer's, W is the other dealers' data with v0, and t = ±t0 + offset with the sign and the offset functions of W (so of the honest projection too, as the sign rule needs). A seat keeps its share of s0.
4. *Stage 2, consensus and release.* The adversary 𝒫 sees the openings and drives the Tendermint model. The seats of a fixed set `curious` (at most f) hand it everything they hold at all times; the seats it corrupted in stage 1, less the curious ones, are corrupted from the first consensus state (if they are more than f the game has no output). It schedules every event, corrupts further seats (at most f in all), reads the kept shares of corrupted and curious seats and the share of value v of every seat that has decided v, gets the secret of any value other than the challenge, decapsulates under any slot key, queries G, and gets one real-or-random challenge for a value that **no seat has decided**; a step in which a seat decides that value is refused. In the model 𝒫 reaches G through the decapsulation interface (a query on a ciphertext `Inr x` returns G x).

**Statement (`tske_e2e_sealed_while_undecided`).** If every second stage of 𝒫 ends with probability 1, makes at most q_D decapsulation queries and at most q_G decapsulation and hash queries together, then

    | Pr[game with the real key answers True] − Pr[game with a random key answers True] |
      ≤ (number of values) × [ 2 · ( Σ over candidates a of ( MLWE(ct_red a True 𝓑) + MLWE(ct_red a False 𝓑) )
                                    + HintMLWE(tail_game True 𝓑) + HintMLWE(tail_game False 𝓑) )
                               + 2 q_G / |M| + 2 q_G δ + 2 ε_k + 2 q_D γ ]

with 𝓑 = `fo_reduction (U.comp_red σ 𝒫)`, every adversary on the right an explicit term.

**Second form (`tske_e2e_sealed_once_decided_otherwise`).** The challenge is for a value such that **a different value has been decided**, and no step is refused. The same bound.

**Every term.**

| Term | What it is | Status |
|---|---|---|
| number of values | `length slot_list`: the reduction guesses the challenge slot | [PROVED] (exact: `rom_release_exact`) |
| MLWE(·) | `Lattice_Assumptions.mlwe.adv chi`: (B, B r + e') against (B, uniform), B uniform, r and e' from the coin distribution `chi`. B is the matrix of a ciphertext (one row per coefficient of u and one for v). Two per candidate | assumption, as a game. 2026/1585 Def. 2 |
| candidates | the values of `sel`, a choice the adversary still has after t0 is public. Under R1 there is none: `cands` is one point and the sum has two terms | [PROVED] for any finite `cands`; "one point for the code" is [READ] of R1 |
| HintMLWE(·) | `hint_mlwe.plain_adv`: (A, A s0 + e0, M, hint M s0 e0 y) against (A, uniform, M, hint M s0 e0 y), no redraw | assumption, as a game. ENP24 Def. 3 with Q = 1. The hint is everything the opening shows of the honest vector: for a pool with two passes, two projections (512 rows) and the release fingerprint's constant |
| q_G / \|M\| | \|M\| the number of messages (2^256): a message the adversary knows nothing of is among its hash queries | [PROVED] |
| δ | decryption failure under a key within the norm bound (`slot_pke.tail`) | assumption; reduced to one coefficient (`tail_union` [PROVED]); §4 |
| ε_k | the slot key is outside the norm bound (`slot_kem.key_norm`) | [PROVED] = N·ε for the sign rule (`key_norm_signs`), ε the detection lemma's error (assumption `projection_proof.sound`); §3, §4 |
| γ | the largest probability of a ciphertext (`slot_kem.ct_spread`) | [PROVED] ≤ max probability of `chi` (`ct_spread_max`) |
| G | a random function drawn before the game; classical queries | the model |

**The adversary classes.** Advantages are differences between two worlds, not distances from 1/2. 𝒫 is any family of probabilistic programs that end with probability 1 under any answers. q_D counts decapsulation queries to any slot; q_G counts those and the hash queries (the reduction asks the hash once for a decapsulation to a slot it made itself).

**The 2f form and the plain adaptive form.** The statement is the 2f form: f adaptive corruptions plus f seats that hand over everything. With `curious = {}` it is the statement for f adaptive corruptions at degree 2f.

## 2. How the three obstacles were closed

Theory `tske_e2e/TSKE_Total.thy` (generic: any session of `Composed_Keygen.composed_release`, any scheme of `fo_scheme`).

1. **Termination.** `wrap_tot 𝒫` is `wrap 𝒫` with `Done False` where `wrap` fails (the first stage corrupted a set the consensus does not allow). The probability of True does not change: `composed_true_total`, proved on the real side (`body2_wrap_tot`) and carried over by `attempts_real_is_ideal`. Then `sim_plossless`, `wrap_tot_plossless`, `couple_from_plossless`: the simulator around the total wrapper ends with probability 1 when every second stage does, given that no attempt is rejected (`ok` holds, as for every session of `adaptive_keygen`) and the simulator's randomness is a distribution. The pattern is the one of `ROM_Release` and `Coupled_ROM` (`plossless_inline`).
2. **Query counts.** `rdecq P`, `pdecq P`: decapsulation queries of the release game and of the protocol game whose ciphertext satisfies P. `conv_count`, `couple_from_count`, `inline_cv_count`, `sim_count`, `wrap_tot_count`: the wrapper and the simulator make the second stage's decapsulation queries and no other. With P = "any" this bounds the hash queries of the IND-CCA adversary, with P = `isl` (a proper ciphertext) its decapsulation queries: `comp_red_hash`, `comp_red_dec`.
3. **The key generation** (`TSKE_E2E.keygen_eq`): `X.tske_keygen = slot_keygen …`, an equation of distributions. The session shares a vector over a field 'f; the slot KEM is over a finite commutative ring 'r. `cfs`, `cfe`, `cfy`, `cfv` are the coefficient maps (bijections onto functions from a finite index type into 'f). The locale assumes that the public image (A s0 + e0, hint M s0 e0 y) is linear over 'f in the coefficients (`e2_lin`) and that every hint value is reached by some mask (`e2_hint`); both hold for hint = R (s0, e0) + y.

`fo_composed` (locale): the composed game with the Fujisaki–Okamoto KEM over G, for every G, averaged. `rom_comp2_secure`: advantage ≤ slots × IND-CCA advantage in the random-oracle model of `comp_red σ 𝒫` = `rel_red (unH (sim σ (wrap_tot 𝒫)))`. `rom_comp2_cpa`: the same against IND-CPA through `fo_correct.fo_cca`. The versions without the check, for stable freshness: `rom_comp2_secure_unchecked`, `rom_comp2_cpa_unchecked`.

`tske_e2e` (locale, `TSKE_E2E.thy`): `slot_kem_ct` with the other dealers' data as `slot_rest rest0`, the coefficient maps, the consensus parameters. Sublocales: `X` (the session of `TSKE_Compose_2f`), `U` and `O` (`fo_composed` for the two freshness predicates). Instance: `toy_e2e` (GF(3329), one coefficient per part, uniform secret and mask, hint s0 + y, four seats, f = 1, seat 0 curious).

**What changed in the model against the third round** (`report-isa-tske-3.md` §5.1): the other dealers are no longer fixed data inside `encaps` and `decaps`. They are a distribution `rest0 A M` on the public matrices, and the sign and offset are functions of the public key including the honest projection. Still required: they are drawn without the honest (t0, v0). R1 gives that for the code.

## 3. ε_k from the sign rule

`tske_e2e/TSKE_E2E_Signs.thy`, locale `tske_sign_rule` over `TSKE_Signs.signed_generation`.

- D dealers; dealer 0 is the session's. The others' contributions and masks `oth A` are any distribution given A, drawn before M. N sign candidates `eps`, fixed before M. Every dealer publishes `proj M x y`. `chW` is the first candidate whose signed sum of published projections is `small`, computed from the public key. The slot key is the signed sum: public part `sg (eps c 0) t0 + stau`, secret `svec`.
- No candidate passes: generation ends without a pool. The model keeps the honest contribution as the key, which is within the bound (`honest_good`); nothing is encrypted to such a slot.
- `key_form` [PROVED]: with candidate c chosen, (slot secret, t − A·secret) is the signed sum of the contributions (`ssum_split0`, `ssum_pair`, `signed_public_key`).
- `key_norm_signs` [PROVED]: over `slot_keygen` with these parameters, the key is outside the bound with probability at most N·ε. It is the assumption `key_norm` of `slot_kem` with ε_k = N·ε. Proof: `selected_key_short` for every fixed (A, s0, e0, y, others), averaged (`spmf_bind_leI`).
- Instance: `toy_sign_rule`.

`tske_e2e/TSKE_E2E_Grind.thy`, in `signed_generation`.

- The matrix of a board b is the answer of a lazily sampled random oracle at b. A board determines the contributions, masks and sign candidates (binding of the commitments is the model, as in `TSKE_Signs`).
- `grinding_bound` [PROVED]: for any adversary with at most q oracle queries, adaptive, the probability that some board it asked about got a matrix under which a candidate passes with a key that is not short is at most q·N·ε. The protocol's own evaluation is one of the q queries. (`ro_step`, `ro_flag_bound` by CryptHOL's `interaction_bounded_by_exec_gpv_bad`, `ro_table_flag` by `exec_gpv_invariant`.)
- **Not inside the composed game.** In `tske_e2e` the matrices are drawn in `slot_pgen`, independent of the dealing. To put the oracle on the board into the composed game, the public parameters of `adaptive_keygen` must be allowed to depend on the first stage's posts. That is a change to `Adaptive_Core` and `Attempts` [NOT DONE].

## 4. The numbers

[READ `params.rs` at the working tree of 22 December (HEAD f9ac4f1 per the code lane's message 18928), `research/params.py` lines 68–70 and 141–165, `research/lemma.py` lines 1–25, `lemma.out`.] I asked the code lane (`tske-code`, successor of `tske-pool`) for the final constants. Its answers (bus, after 19007): the constants are final and unchanged since 76f34c9 (Q = 737281, K = 4, N = 256, ETA = 2, ETA_Y = 4416, DV = 5, ROWS = 256, NOISE_CAP = 12538, RHO = 25.46, AGG2 = 4002348764, CANDIDATES = 128, at most 2 passes since f9ac4f1); no constant is being corrected; the decryption-failure figure is a sub-Gaussian bound with a union over the 256 coefficients (`params.py`, `tau`, line 68), not an exact convolution; the detection lemma's tail is 2^-136 (`lemma.out` lines 76–77), proved by its author alone. The code has since moved to 9c7077f (a salted commitment to (t, v) in phase 5, one challenge for all dealers); the model has no hash commitments, so that is covered only as far as the third round's "treated like the roots".

**γ.** [PROVED `ct_spread_max`] γ ≤ max_x Pr[chi = x]. For the code `chi` is a ring element with 256 coefficients from the centred binomial with parameter 2, whose most likely value 0 has probability 3/8: γ ≤ (3/8)^256 < 2^-362 [ARGUED from the definition of the sampler; the theory's `chi` is abstract]. All K·256 coefficients of e1 are determined, so the true value is (3/8)^1024; one ring element is enough.

**δ.** [PROVED `tail_union`] δ ≤ (number of coefficients) × δ1 when the decoder tolerates every noise whose coefficients are all within the margin and one coefficient is outside it with probability at most δ1. For the code [ARGUED; this is what `params.py` computes as `CAP_PER_Q`]:

- one coefficient of the noise is Σ_j a_j X_j + e2 + c_v, with (a_j) the coefficients of (s, e) up to sign and order, X_j independent centred binomials of parameter 2 (variance 1), |e2| ≤ 2, |c_v| ≤ ⌈q / 2^(DV+1)⌉ = 11521;
- the decoder's margin is q/4 = 184320.25;
- **the one inequality that is assumed**: for independent centred binomials X_j of parameter 2 and real weights a, Pr[ |Σ a_j X_j| ≥ T ] ≤ 2 exp(−T² / (2 ‖a‖²)) (sub-Gaussian with variance proxy 1; it follows from E exp(t X) = cosh(t/2)^4 ≤ exp(t²/2) and Chernoff). The library's Hoeffding inequality gives the proxy 4, which is not enough for the code's constants;
- with ‖(s, e)‖ ≤ NOISE_CAP = 12538 and T = 184320.25 − 11521 − 2 = 172797.25: δ1 ≤ 2 exp(−(172797.25/12538)²/2) and δ ≤ 256 δ1 = 2^-128.0. The margin is thin: T/NOISE_CAP = 13.782 against the 13.781 that 2^-128 needs. `params.py` does not subtract e2; the floor in NOISE_CAP happens to cover it.

**ε, and ε_k.** The detection lemma (crate report; `lemma.py`): for rows with entries 0, +1, −1 with probabilities 1/2, 1/4, 1/4, every x with ‖x‖ ≥ b, every shift y, and q ≥ 40 b: Pr[ ‖R x + y mod q‖² ≤ ρ b² ] ≤ exp(u ρ)(Φ(u) + ε_q)^rows. For rows = 256, ρ = RHO = 25.46: ε ≤ 2^-136, with b = NOISE_CAP and q / b = 58.8. It is the assumption `projection_proof.sound` with `short` = "‖(s, e)‖ ≤ NOISE_CAP" and `small` = "squared norm at most AGG2 = ρ·NOISE_CAP²". Its proof bounds a supremum numerically; not formalized. Then:

- ε_k ≤ N·ε = 128 · 2^-136 = 2^-129 per projection matrix [PROVED from ε, `key_norm_signs`]; with two passes, 2 · 2^-129 [ARGUED: a union over the passes; the second pass is not in the model];
- with the matrix from a hash that the adversary evaluates on q_H boards: q_H · 2^-129 [PROVED from ε, `grinding_bound`]. At q_H = 2^64 that is 2^-65. This is the number to print if the seed is not from an unpredictable beacon.

**What the code lane should know** (sent on the bus): nothing in the code has to change for these statements. Two remarks: `params.py` should subtract the bound on e2 when it derives NOISE_CAP, so that the 2^-128 does not rest on the rounding; and the proof needs the other dealers committed before the honest (t0, v0) is visible while the sign may depend on v0, which the planned commit-then-open of the projection keeps.

## 5. Files and build

| File | Lines | Content |
|---|---|---|
| `isabelle/tske_e2e/TSKE_Total.thy` | 440 | total wrapper, termination, counts; `fo_composed` |
| `isabelle/tske_e2e/TSKE_E2E.thy` | 410 | the session of the slot key, `keygen_eq`, the two theorems, `toy_e2e` |
| `isabelle/tske_e2e/TSKE_E2E_Signs.thy` | 270 | `tske_sign_rule`, `key_norm_signs`, `toy_sign_rule` |
| `isabelle/tske_e2e/TSKE_E2E_Grind.thy` | 130 | the sign rule with a random oracle on the board |
| `isabelle/tske_e2e/TSKE_E2E_Numbers.thy` | 130 | `ct_spread_max`, `tail_union` |
| `isabelle/tske_e2e/TSKE_E2E_Dealers.thy` | 120 | `pick`, `least_dealer`, `least_dealer_adv` |

Changed: `fo/FO_Transform.thy`, `tske_cca/TSKE_CCA.thy`, `tske_cca/TSKE_CCA_Release.thy` (`dec pk sk`, `vec_of pk sk`); header text of `tske/TSKE_Release.thy`, `tske/TSKE_KEM.thy`, `tske_cca/TSKE_CCA.thy`, `tske_compose/TSKE_Compose.thy`, and the comment at `projection_proof` in `lattice/Lattice_Assumptions.thy`. Deleted: `tske/TSKE_FO.thy`. `ROOT`: `TSKE_FO` removed from `TSKE_Release`; one session added, `TSKE_E2E in tske_e2e = TSKE_Compose` with `sessions TSKE_CCA TSKE_Release FO_Transform Lattice_Assumptions`.

**Build.** **f2, persvati, rc 0, 22 December 06:00 EST.** No `sorry`, no `quick_and_dirty`.

```
Finished TSKE_Release (0:01:58 elapsed time)
Finished Release_E2E (0:06:51 elapsed time)
Finished TSKE_Compose (0:02:22 elapsed time)
Finished TSKE_CCA (0:01:17 elapsed time)
Finished TSKE_E2E (0:04:56 elapsed time)          (FO_Transform: current since build d1, rc 0)
```

What was built, exactly.
- Sessions `TSKE_Release`, `TSKE_Compose`, `FO_Transform`, `TSKE_CCA`, `TSKE_E2E` **under their own names**, with the session entries of the tree's ROOT.
- The TSKE sources (`tske/`, `tske_cca/`, `fo/`, `tske_compose/`, `lattice/`, `tske_e2e/`) are the files in the tree: compared with `diff -r` after the build.
- **The parents are the tree as it was at 04:25 EST** (`threshold_mlkem/`, `coupling/`, `mpc_adaptive/`, `mpc_active/`, `e2e/`). Since then another lane changed `e2e/Availability.thy` and added `e2e/Release_Decoder.thy` to `Release_E2E`. A build against the tree of 05:35 (f1) did not get past that session: one `by` at line 1263 of `Release_Decoder.thy` ran for 200 seconds without ending, and I stopped my build (process group 3782904). So `TSKE_Compose` and `TSKE_E2E` are **not** built on the current `Release_E2E`; nothing of mine depends on the two changed files, but that is not a build.
- Not built: `Lattice_Assumptions` as a session of its own (its three theories that the TSKE sessions import are checked inside `TSKE_Release`; `Lattice_Rank1` is not).

How the sessions were built under their own names without writing the shared heaps: a lane-private Isabelle user home (`/home/ember/mdpool/isabelle/work/tske-e2e/home`) with copies of the five base heaps (HOL-Analysis, HOL-Probability, Probabilistic_While, CryptHOL, Game_Based_Crypto, 686 MB). The sources are the tree's, unrenamed, with the tree's ROOT.

Scripts and the lane ROOT used during development (it has a helper session `TE_Mid` so that a rebuild of `TSKE_E2E` does not recheck the FO and TSKE theories): `lanes/L4-crypthol-games/isa-tske4-logs/`.

## 6. What is not proved

In the order I would take them.

1. **A game with every dealer.** `least_dealer_adv` says: for a dealer set with more seats than the first stage can corrupt (every seat dealing: 3f + 1 > 2f; `all_deal_honest_outside` gives f + 1 outside), the advantage of any adversary is at most the sum over the dealers i of the advantage of `pick Dl i 𝒫`, for which dealer i is not corrupted before the opening (`pick_undealt`). That is at most (number of dealers) × the largest term: log2(dealers) bits. It is a statement about the model's game, in which the dealer is the same object in every term. A game that contains every honest dealer's dealing, the other honest dealers simulated by the reduction, is not built. I expect the loss to be zero there, as the third round argued: by R3 the reduction can decide at the phase-6 posts which uncorrupted dealer carries the challenge, because everything on the board before is independent of the contribution [ARGUED]. The pool-completes-without-a-named-dealer rule (46b977a) is not in the model beyond "the image of every pass is public".
2. **The first stage has no hash.** σ is a function of the views. In the code the generation uses hashes (commitments, challenges, the projection seed). `grinding_bound` covers the projection matrix beside the game; the commitments' hiding and the challenges are not modelled.
3. **Public parameters independent of the dealing** (third round §5.2): unchanged inside the composed game; see §3.
4. **The hash is reached through decapsulation queries** in the statement. The equivalent statement with a separate hash oracle for the second stage needs one more simulation at the level of the protocol oracle (as `release2_is_oracle` at the level of the release game). Not written.
5. **δ and ε**: the two tail inequalities of §4.
6. **The opening publishes more than the code** (third round), **abandonment after the posts**, **round keys**, **per pool against per slot**, **the erasure of temporaries in the code**: unchanged from `report-isa-tske-3.md` §5, items 3 to 8.
7. **Quantum queries**, and IND-CCA of the whole ciphertext (the AEAD under the KEM key): unchanged from `report-isa-fo.md` §9.
8. `Lattice_Hints.redraw_vs_plain`, `Lattice_Sampling`, `Lattice_Rank1` are not used by the end-to-end theorem.

## 7. Assumptions of the end-to-end theorem, by name

| Name | Kind |
|---|---|
| `mlwe.adv chi`, `hint_mlwe.plain_adv` | games, advantage terms on the right |
| `slot_pke.decode_tol`, `slot_pke.tail` (δ) | locale assumptions; instance `toy_e2e` |
| `slot_kem.ct_spread` (γ) | locale assumption; dischargeable by `ct_spread_max` |
| `slot_kem.key_norm` (ε_k) | locale assumption; dischargeable by `key_norm_signs` given `projection_proof.sound` |
| `slot_ct`: finite `cands`, `sel` in it | locale assumptions |
| `tske_e2e`: `e2_bij`, `e2_lin`, `e2_hint`, `e2_rest`, slots, points, `curious` | locale assumptions; instance `toy_e2e` |
| G a random function, classical queries; σ without G | the model |
| 𝒫 ends with probability 1; q_G, q_D | hypotheses of the theorem |

`ct_spread_max` and `key_norm_signs` are stated in the form of the assumptions they discharge. I did not write the locale that has them discharged (a `tske_e2e` whose parameters are those of `tske_sign_rule`); it is plumbing of some forty parameters.

## 8. Process

- **Read.** The two predecessor reports in full; `TSKE_Compose.thy`, `TSKE_Compose_2f.thy`, `TSKE_Compose_Shape.thy`, `Composed_Keygen.thy`, `TSKE_CCA_Release.thy`, `TSKE_KEM.thy`, `TSKE_Signs.thy`, `Lattice_Hints.thy` in full; `TSKE_CCA.thy` (all statements, the instance); `Attempts.thy` (definitions of the game and the simulator, the two locales); `Threshold_Release.thy` to line 278; `Coupled_Release.thy` to line 120; `Random_Function.thy` lines 80–200; `FO_Transform.thy` (the locale, the definitions, the theorem statement); `TSKE_Dealers.thy` (statements); `params.rs` in full; `params.py` and `lemma.py` at the lines named in §4; the TSKE headings of `audit-4.md` (P1-7, P1-8) and the TSKE lines of `audit-4-astra.md`.
- **Not read.** The proofs of `FO_Transform` and `Attempts`; `Adaptive_Core`, `Adaptive_Sim` beyond the definitions I use; `TSKE_DKG`, `TSKE_Verify`, `TSKE_Avail`, `TSKE_Generation`; `Lattice_Sampling`, `Lattice_Rank1`; the crate beyond `params.rs`; `main.tex`; ENP24 and HHK17.
- **Builds.** persvati, one at a time, 31 in all (p0, d1, e1–e15, s1–s3, g1–g3, f1, f2). Two were stopped by me, each by its PID file's process group after reading `ps` for it: g1 (group 3626052), looping in a rewrite of mine whose right side contained its left, and f1 (group 3782904), waiting in another lane's theory (§5). hbox was at load 107 with its three slots held when I started and the Mac at 142, so nothing was built on either.
- **Machines.** persvati: `/home/ember/mdpool/isabelle/work/tske-e2e/` (sources, logs, and the private Isabelle home with its heaps, about 1 GB). Left in place; it is this lane's and can be removed.
- **Shared files.** `isabelle/ROOT` (TSKE lines only), the files listed in §5, this report, `isa-tske4-logs/`. pqtr: `papers/tske/OUTLINE-NOTES.md` (appended). Nothing committed.
- **Bus.** Two messages to the code lane (18938 to `tske-code`; an earlier one to `tske-pool`, which has a successor). One message from it read (18928).
