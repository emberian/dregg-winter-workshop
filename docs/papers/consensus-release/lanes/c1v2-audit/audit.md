# Cold audit: `crates/pqtr-c1` (C1 v2) at `bffd646`

2026-12-21. Target: `~/dev/pqtr` commit `bffd646` (branch `dev`), audited in a copy (`git archive bffd646`) at
`<scratch>`, target dir beside it. `~/dev/pqtr` was not modified. No commit after `bffd646` touches `crates/pqtr-c1` or `docs/c1`.

Tags: [READ] file:line in the copy (paths relative to `crates/pqtr-c1/src/` unless stated); [RAN] command in the copy; [INFERRED] my reasoning.

I read spec.md, theorem.md, params.md, tests.md, IMPLEMENTATION_NOTES.md and every source module before reading the builder's report (`docs/reports/pqtr-c1-v2.md`). Findings 1–3 are not in the report or the notes.

My audit tests are in the copy at `src/tests/audit_v2.rs` (registered in `src/tests/mod.rs`). For the bias test I made `ibe::rounding_bias` `pub(crate)`. That is the only change to library code in the copy.

## Counts

**P0: 1. P1: 2. P2: 11.**

## Answer

**Is C1 v2 as built a threshold IBE secure against f static Byzantine validators with guaranteed release, and does it close every v1 P0?**

**Secrecy: yes, but only in the model the crate actually runs.** That model has a synchronous Prep in which the honest committee member's dealing always qualifies.
- Every v1 attack I replayed now fails.
- I found no way for f validators to plant, bias or steer the key, and no way to read an unreleased identity, inside that model.
- Under the model that spec.md §5 and theorem.md §1 step 3 state, the guarantee does not hold. There the Prep qualified set is "fixed by a decided block, or by 2f+1 acknowledgements", consensus runs under partial synchrony, and nothing gives Prep synchrony.
  - A pool whose one honest dealer misses the window is installed anyway.
  - Its first release hands the f corrupt dealers the master secret s (finding 1, [RAN]).

**Guaranteed release: no, as built.**
- A network party with no key can permanently block release with forged messages carrying junk signatures (finding 2, [RAN]).
- Release also depends on Prep having finished at every honest validator before the height is decided. Nothing enforces that (finding 3).
- The robustness argument itself (RS decoding at radius f, 2f+1-agreement certificates, ζ and ω only after a verified decision, pools kept across timeouts) is correct in the code. I re-ran its tests.

**v1 P0s:**
- One-validator master-key hijack: **closed** [RAN R-1].
- "Theorem 1 false as stated": the |C| ≤ f restatement fixes P0-2. It **reopens** in a new place: Hyb1 assumes an honest dealer in every pool, and the protocol does not provide one (finding 1).
- "No guaranteed release": **closed in design and in the reliable-delivery simulation, not in the code under an adversarial network** (findings 2–3).

The v1 P1s:
- unauthenticated certificates, circular w-fixing, erase-on-timeout, Fork2 grinding, 64-row V3S: **all closed** [RAN];
- vote validity is independent of extensions [RAN]. Finding 2 is a side door: an extension can still poison a validator's message buffer.

## What the v1 attacks do now [RAN]

The builder ported the three L20 attacks (`lanes/L20-c1-audit/tests-with-audit-attacks.rs`) as attacks that must fail. I read the ports against the originals:
- `src/tests/dkg.rs:21-164`: the same Lagrange-inverse rewrite of `vk_j`, plus an f-coalition on a second polynomial.
- `src/tests/release_tests.rs:24-171`: unsigned and replayed DCs, and a steered `w' = t − β`.
- `release_tests.rs:174-249`: a second identity on one pool, and a real fork certificate from a quorum of equivocators.

Each one also runs the v1 mechanism through a `Mech` switch and asserts that the attack then succeeds, so the tests are not vacuous.

`target/release/deps/pqtr_c1-*  --exact tests::<module>::<name>`, one test at a time. All passed:
- R-1 `c1v2_dkg_single_corrupt_vk_cannot_set_mpk`
- R-2 `c1v2_release_rejects_unauthenticated_or_forged_decision`
- R-3 `c1v2_no_fork2_path_and_one_identity_per_pool`
- R-4 `c1v2_w_certificate_agreement_rule`
- R-5 `c1v2_release_robust_to_f_kernel_preserving_shares`
- R-6 `c1v2_attribution_of_off_polynomial_shares`
- R-7 `c1v2_pool_survives_late_round_decision`
- R-8 `c1v2_no_key_material_or_omega_before_decision` and `c1v2_l12_four_round_schedule_exposes_nothing`
- R-9 `c1v2_vote_validity_independent_of_extensions`
- R-10 `c1v2_v3s_384_rows_and_fs_binding` and `c1v2_v3s_64_rows_is_grindable`
- R-11 `c1v2_dkg_rank1_mpk_full_precision`
- R-13 `c1v2_decryption_noise_worst_case_dealers` (2^8 encryptions; margins within 0.01 bit of the report's 2^16 run: P-R4096 1.32 bits at slack 20.6, N2000 1.04 bits)
- R-15 `c1v2_releaser_oblivious_and_subset_agreement`
- R-16 `c1v2_gaussian_sampler_precision`
- `c1v2_dealing_complaints_blame_only_the_guilty`
- `c1v2_prep_committee_has_f_plus_1_and_needs_one_qualified`
- `c1v2_dkg_needs_n_minus_f_qualified_dealers`
- `c1v2_rs_decoder_radius_and_agreement`
- `c1v2_v3s_spectral_bound`
- `c1v2_slot_bound_release_is_one_message_after_decision`
- `c1v2_decomp_ties_follow_algorithm_1`
- `c1v2_f_plus_1_long_term_shares_are_the_trapdoor`

That is 24 of the crate's tests, 24 passed. I did not run the `_n100` test, R-12, R-14 or the mutation runner.

My four tests (`audit_v2_*`) also pass. Each one asserts that its attack succeeds, or, for the bias test, that the correction is the mean.

## Findings

### P0-1. A Prep pool with no honest qualified dealer is installed, and its first release reveals the master secret s

Evidence:
- [READ `validator.rs:538`] `prep_finish` installs the pool whenever `qualified` is non-empty.
- [READ `params.rs:199-203`] The committee has exactly f+1 members, so "≥ 1 qualified" does not imply "≥ 1 honest qualified".
- The DKG has the corresponding guard [READ `validator.rs:443-451`: abort below n − f qualified, "fewer than f + 1 qualified dealers are guaranteed honest"]. Prep has none.
- Spec §5 states the needed property as a fact: "At least one is honest" (spec.md:95) and "The qualified set V_π^q (≥ 1 honest) is fixed by a decided block, or by … 2f+1 acknowledgements" (spec.md:99). It gives no mechanism.
- theorem.md:87 (Hyb1) uses it: "for each pool, p = p_known + p_fresh from one honest dealer h*".
- theorem.md:135 assumes synchrony only for the DKG.

The attack, [RAN `audit_v2_prep_without_honest_dealer_leaks_master_secret`], n = 7, f = 2, pool 4 with committee {4, 5, 6}:
- The adversary is {5, 6}. Validator 4 is honest but its dealing does not qualify. I model this as an invalid header, which is dropped without evidence, as a dealing that missed the window would be.
- Validator 4 is in the simulator's corrupt set only so that the hook can stand in for the missed window. Its keys are not used.
- Every validator installs pool 4. Height 4 is decided and released normally.
- The adversary computes s·c0 = z1 − Σ p1_j from the public key and its own two dealings, then s = (s·c0)·c0⁻¹ in the NTT domain.
- `assert_eq!(s_rec, s_true)` passes. `extract_with_trapdoor` then opens a ciphertext for an identity that was never decided.

Why this is P0 and not a caveat:
- Under the partial synchrony that theorem.md states for consensus and post-decision messages, it takes f Byzantine validators plus a delay on one honest node. Both are inside the adversary's power before GST.
- The result is total and permanent: s, then every identity of the epoch.
- The crate's harness never reaches this state, because `Sim::run_dealing` is synchronous and an honest dealer always answers. The builder records "complaint rounds synchronous" as Assumption 1 in the report. Neither the spec nor theorem.md does, and the code has no guard to fall back on.

Fix:
- Make "an honest dealer is in the qualified set" a counted rule, as in the DKG. Committee of 2f+1 (or all n), and a pool is valid only with ≥ f+1 qualified dealers, fixed on-chain. Corrupt members cannot veto, because f+1 honest dealers qualify after GST. The cost is about 2× Prep dealing.
- Keeping committee f+1 forces a choice between accepting zero-honest pools and letting one corrupt member veto the pool.
- State the Prep timing model in theorem.md.
- Add the converse test (the honest dealer missing gives no pool) next to `c1v2_prep_committee_has_f_plus_1_and_needs_one_qualified`. That test currently only checks the case where the corrupt dealers are dropped.

### P1-1. Forged messages in the early buffers block release permanently

Evidence:
- [READ `validator.rs:889-890`, `899-900`] A PreMsg or RelMsg for a height the validator has not decided yet is buffered by claimed signer with `or_insert`, before any signature check: `early_pres.entry(height).or_default().entry(m.signer).or_insert(m)`.
- [READ `validator.rs:697-707`, `728-736`] On decision the buffer is drained through `accept_pre` and `accept_rel`, which drop the forged message for its bad signature. The real message from that signer was discarded on arrival, because the slot was taken.
- There is no retransmission (IMPLEMENTATION_NOTES §2.4 item 6), and no honest node broadcasts `WCert` (only tests construct one).
- The forged message needs no key and need not even carry the right ω or identity. Any `PreMsg{height: h}` under an honest index works, sent as a standalone message or as a vote extension (extensions go through the same `on_pre`).

The attack, [RAN `audit_v2_forged_early_pre_blocks_release`], n = 7, f = 2, corrupt {5, 6} silent in ω and ζ:
- Validator 0 decides first. Junk-signed copies of "0's" PreMsg reach validators 1–4 before the real one and before they decide.
- Output: `forge=true: W certified at 0..4: [true, false, false, false, false]; zeta sent: [1, 0, 0, 0, 0]; released: false`.
- Control (the same schedule without the forgery): `[true, true, true, true, true] … released: true`.
- At n = 3f+1 with f silent, a validator needs every honest ω, so one poisoned slot per honest validator is enough. Poisoning f+1 honest validators leaves ≤ f ζ on the wire.

This breaks Theorem 3 item 2 ("once all honest PreMsg(h) are delivered, a WC_h exists") for the implementation: every honest message is delivered and none is used.

Fix:
- Verify (signer < n, signature, `pool`, row length) before buffering, or keep every distinct message per signer.
- [RAN] With `&& m.verify(&self.roster)` added to both buffer conditions in the copy, the same test releases (`forge=true … released: true`). I then restored the file.
- Separately: messages for heights beyond `tm.height + 1` are dropped and there is no state sync. That is acknowledged, but it is a second permanent-unreleasability path.

### P1-2. Release requires every honest validator to hold pool π(h) at decision time; nothing enforces it

Evidence:
- [READ `validator.rs:678-696`, `563-566`] ω is made only inside `on_decided`. With no pool, the validator records `PoolRefused{NoPool}` and never sends ω for that height, even if `prep_finish` installs the pool later. `make_rel` would then accept the `Unused` pool, `validator.rs:614`, but ζ needs a W-certificate.
- At n = 3f+1 with f silent, one honest validator without the pool means 2f < 2f+1 ω, so the height is unreleasable forever.
- Nothing ties a height's proposal validity to its pool being dealt and qualified (spec §3 "window of W heights, or on demand"; the code does not implement on-demand). The report's Assumption 2 ("the pool for the height was dealt before the decision") is a deployment obligation that Theorem 3 does not list.

Fix:
- A block at height h is valid only if pool π(h)'s qualified set is already on-chain. This also closes P0-1's window question.
- Add a late-ω path: send ω when the pool appears after decision.

### P2 findings

1. **The V3S modulus (A1, disclosed).** The large-norm lemma's range condition fails modulo q for the mask dealing (bound 2^47.5 against 2^45.4 allowed). Theorem 3 item 3 and the noise budget rest on that bound.
   - My view [INFERRED]: not exploitable as an attack.
     - A mask of ‖x‖₂ ≲ 2^54 has row sums Rx below q/2 = 2^60, so nothing wraps and the integer argument catches it.
     - Wider vectors give near-uniform projections mod q and fail the norm check by roughly 2^10 per row.
   - Still, theorem.md cites ENP24 Thm 3 at 384 rows without this condition. Implement q_V3S as ENP24 §6.4 does, or state the gap in theorem.md.
2. **The decoder does not verify all columns** [READ `shamir.rs:424-451`]. spec.md:153 says "then verify on all columns". The code interpolates from the first k rows that agree on three random combinations.
   - Safe in the ROM (q⁻³ ≈ 2^-183 per hash query, coefficients bound to all signed messages).
   - A wrong ω row slipping through would steer c0 (v1's P1-3 effect).
   - An exact check of the agreeing rows costs O(m·k·cols) and removes the ROM dependence.
3. **`prep_finish` overwrites any existing pool state** [READ `validator.rs:549`]. If Prep is ever re-run for a pool, `Locked` or `Consumed` becomes `Unused`. Not reachable in the harness; it should refuse.
4. **Vote and Proposal signatures do not bind the chain or the epoch** [READ `consensus.rs:51-62`, `74-83`]. This is acknowledged in report §5 item 9.
   - With shared keys across chains, or heights restarting per epoch, an old DecisionCert verifies [READ `consensus.rs:97-120`]. It forces a decision, and so a release of an identity that the current chain never decided. Theorem 1's "no other DC_h exists" fails then.
   - Fix: bind (chain_id, epoch, roster id) in `Vote`/`Proposal`.
5. **The release budget and the (n, f) for which a profile was derived are not enforced.**
   - [READ `params.rs:160-171`] `Setup::new(P_R4096, 2000, 666)` is accepted, though P-R4096's noise budget was derived for f = 33.
   - Nothing counts releases against `log2_releases` (2^36, or 2^30 for N2000: 34 years at 1/s, 3.4 years at 10/s).
   - Both are C4 and C5 preconditions.
6. **`encrypt` takes the KEM seed from the caller** [READ `ibe.rs:275-283`]. The AEAD key depends only on (mpk, id, seed), and `pqtr_core::body` uses a fixed zero nonce ("each key MUST be fresh", `pqtr-core/src/body.rs:2`). Reusing a seed for two messages to one identity reuses the ChaCha20 keystream. Draw the seed inside `encrypt`, or name the obligation in the API.
7. **Signature verification is memoised on objects with public mutable fields** [READ `msg.rs:89-152`]. A body changed through `&mut` after `verify()` stays "verified" under the same roster. Not reachable through the network path. It is a footgun for any future in-process caller.
8. **The DKG seeds can be selected.**
   - [READ `validator.rs:452-468`; `dealing.rs` `judge_dealer`] Salts are revealed in round 2, and qualification is decided after round 3. Each corrupt dealer can therefore choose, after seeing the honest salts, whether its salt and its dealing count. That gives up to 3^f candidates for (a, t, b).
   - a is fixed only after every dealing, so no trapdoor can be planted (I checked that order).
   - ε_setup has no term for the ROM guessing loss. At n = 2000 the choice is unbounded in practice. No attack is known to me.
9. **The rounding-mean correction** (`ibe::rounding_bias`, commit `cace86c`) is correct and safe, but it is in no spec document.
   - [READ `ibe.rs:322-364`] The sign and magnitude are right. For a negacyclic product, (𝟙·y)_i = Σ_{j≤i} y_j − Σ_{j>i} y_j, the noise contains −½·𝟙·(c0 + z3), and the code adds +½·𝟙·(c0 + z3).
   - The lifted error of round-half-up is uniform on {−2^(ν−1)+1, …, 2^(ν−1)}, mean ½.
   - [RAN `audit_v2_rounding_bias_is_the_mean`, P-R4096-N2000, f = 666, slack 20.6, flat ± pattern, 96 encryptions]:
     - mean of the corrected noise +1.3·10^15 (≈ 2^50.2, under one standard error once the coefficients' correlation is accounted for);
     - mean bias 2^57.81;
     - max |e| 2^57.51 corrected against 2^58.65 uncorrected, with q/4 = 2^60.
   - It leaks nothing: it is a deterministic function of the key, which the decryptor holds and which is public after release, and the FO re-encryption check makes Dec's output a function of valid ciphertexts only.
   - It is applied on the only decapsulation path (`kem_decaps_raw`).
   - R-13's sign pattern is meaningful as a mutation test. It is within about 12 % of the L∞-worst pattern for each of the 256 coefficients and L2-worst by Cauchy–Schwarz. With the correction in place, the residual is L2-only, so the pattern no longer matters, as it should.
   - Put the correction in spec.md §10 and in params.md's noise accounting (theorem C5).
10. **The slot-bound mode is outside Theorem 1.** ω is sent before the decision (`Config::slot_bound`). The notes cite an L22 [INFERRED] game. Off by default; it should be marked as not covered.
11. **Parameters (task item 5).**
    - [RAN Miller–Rabin] Both moduli are prime and ≡ 1 mod 8192 (0x1ffffffffffde001; 2^62 − 65535).
    - ESTIMATES.md §3 confirms P-R4096: key 245.9 / ct 229.8 / MSIS 308.7 MATZOV, and 222.8 / 207.3 / 287.0 Core-SVP. The cross-checks in params.md are 0.6 bit high.
    - Unchanged by the Q = 2^36 change [INFERRED: σ0 is the target and σ̃_p is solved from C4, which I rechecked as 2^36.39 → σ_p,deal 2^37.05].
    - Not covered:
      - MSIS at the code's 2B_z = 2^55.54 (estimated at 2^54.6; about one bit of norm, a few bits of cost);
      - P-R4096-N2000 has no estimator run at all;
      - the exact decryption-failure probability. R-13 is a Gaussian tail extrapolation of a measured rms, not a bound.
    - Ring structure (ESTIMATES §8): the 3-smooth degrees were not adopted, and staying at X^4096 + 1 escapes nothing. Rank 1 at degree 4096 with q = 2^61 and narrow errors is the direction in which the quasi-polynomial quantum line scales best. q is below 2026/3208's sufficient threshold (2^72·H²), but that threshold is not a barrier. Read 246 as classical bits only.
    - Erasure hygiene: aggregates, pending shares and decrypted envelope plaintexts are not zeroized (`dealing.rs` `DealingState`, `validator.rs:543`). This is irrelevant to static corruption, but spec §1 claims "compromised key storage" coverage.

## Theorem.md

- **Theorem 1** matches the code except in two places:
  - the honest-dealer-per-pool step in Hyb1, which the protocol does not provide (P0-1);
  - "no other DC_h", which needs chain and epoch binding (P2-4).
- The rest matches. Honest ω and ζ only for the locally decided identity [READ `validator.rs:668-718`, `806-836`; RAN R-8]. One identity per pool [RAN R-3]. w from the honest polynomial [RAN R-4].
- No premise is vacuous: C4 needs σ_s,hon > √2·σ0, and 23.3 > 4.45.
- **Theorem 3** is plausible under its stated assumptions plus three unstated ones:
  - a Prep that is synchronous or honest-counted (P0-1);
  - pool readiness before decision (P1-2);
  - the V3S modulus lemma (P2-1).
  The implementation additionally breaks item 2 (P1-1).
- **Attribution** holds. I found no path to evidence against an honest validator. The certificates' polynomial is the honest one by Lemma A, and honest values lie on it. `Open` complaints are judged, not believed [READ `dealing.rs` `judge_open`; RAN `c1v2_dealing_complaints_blame_only_the_guilty`, `c1v2_attribution_of_off_polynomial_shares`].
- **Forks** need f+1 equivocators, who hold S anyway. The concession adds no exposure inside |C| ≤ f [INFERRED; RAN R-3's out-of-model fork branch: one ω per pool even under a fork].

## What is solid

- [READ, RAN] mpk from the 2f+1-agreement decode, never from a fixed subset.
- [READ, RAN] Certificates are authenticated end to end: DC quorum on (h, r, id(block)), and W-certificates and ζ bound to (h, id, w).
- [READ, RAN] Degree f, so the RS radius is f, and Gao decoding is correct.
- [READ, RAN] Pools per height, no erase on timeout, Locked/Consumed state machine.
- [READ, RAN] Vote validity is independent of extensions.
- [READ, RAN] V3S with 384 rows and a challenge bound to (session, block, dealer, rows, dim, root).
- [READ, RAN] `Open`/`Missing` complaints with per-session keys.
- [READ, RAN] FO with a constant-time re-encryption compare.
- [READ, RAN] ν_b = 0.
- [READ, RAN] Decomp ties round away from zero.
- [READ, RAN] Shamir simulation consistency (all vk published, rank-1 vk higher coefficients masked).

## What I did not check

- The `_n100` R-5 run, R-12 (d = 4096 NTRUSolve), R-14 and `mutate.py`. I took the report's logs for these.
- The n = 2000 benchmark.
- Gaussian sampler internals beyond running R-16.
- The ML-DSA wrapper and the Merkle code in `pqtr-core`.
- Timing side channels.
- The proofs in ENP24, 2026/1920 Lemma 4.1, 2026/021 and KLSS23, against their sources. I took theorem.md's citations as given.
- Whether 2026/021's own analysis has the rounding-mean issue.
- Tendermint liveness under adversarial scheduling beyond the crate's tests (for example, the `future_votes` cap of 8n can be filled by f validators' own future-height votes, `consensus.rs:345-352`; there is no gossip layer).
