# Design: soundness of the PIOP verifier against `Dsig.Ir.Sat`

Theorem-chain action item 3. Today no Lean theorem says what an accepting `dsig-piop` verifier
establishes, so every descriptor soundness theorem (`*_sound : Sat d pub w → spec`) has no
consumer on the proof side. This file fixes the statement before the proof is built.

## Statement

The extracted witness is the committed columns: the proof's commitments are oracles, the
verifier's output `Claims` are evaluation claims on them, and the theorem quantifies over the
prover's committed tables `C` (one multilinear table per committed column, as
`TwistEndToEnd` does for Twist).

```
theorem piop_sound (d : CanonicalDescriptor) (pub : PublicAssign d) (C : Committed d)
    (P : PiopProver d)          -- every message is any function of the challenges before it
    (hS : S.Nodup) :
    ¬ Sat d pub (C.toWitness) →
    countTuples S (fun ch => Accepts d pub P ch ∧ ClaimsHold d C P ch)
      ≤ piopErrorNumerator d * |S| ^ (numChallenges d - 1)
```

`C.toWitness` is the committed columns read on the Boolean hypercube, the witness that
`Sat` is about. The contrapositive is the knowledge statement: an accepting run whose
output claims hold on `C` makes `C` a satisfying assignment, except on that fraction of the
challenges. `ClaimsHold` is discharged by the PCS (WHIR or the binary PCS), whose own
soundness is a separate theorem, and the composition is a corollary.

## The verifier modelled (`verifier.rs::verify_deferring`, step for step)

1. Statement binding (`protocol::bind_statement`): transcript only, no soundness content.
2. Bus challenges `alpha` and the powers of `beta` (LogUp random linear combination).
3. Per zerocheck table: powers of `gamma` (gate batching), `tau` (`log_rows` values), a
   sumcheck of `sum_x eq(tau, x) sum_g gamma^g gate_g(cols(x))` against claim 0, and the final
   check of the reduced claim against `eq(tau, r) sum_g gamma^g gate_g(claimed evals)`.
4. Per LogUp table: the fractional-sum GKR (`logup::verify`): per layer a degree-3 sumcheck
   reducing `(p, q)` claims, and the leaf check against the claimed column evaluations.
5. Bus balance: roots' fractions sum to zero, denominators nonzero.
6. Output claims: every claimed column evaluation at its point.

## Error terms (each from a theorem that exists, or is noted as missing)

- gate batching by `gamma`: `#gates - 1` roots (Schwartz–Zippel in `gamma`,
  `Dsig.Piop.Core.schwartzZippel_roots_le_deg`);
- `tau`: the zerocheck polynomial is multilinear in `tau`; `log_rows` roots;
- each sumcheck: `sumcheck_sound_terms` (`Dsig.Piop.TwistMultilinear`, any field, any term
  summand), degree times rounds;
- LogUp: `clearedLogUp_sound` (`Dsig.Piop.Core`) for the `alpha`/`beta` combination, plus the
  GKR layers' sumchecks;
- Sat's LogUp side is `Dsig.Ir.LogUpBridge.logupPullSat_sound_row`.

## Steps

1. The Lean verifier `Accepts` as a computable function of descriptor, public input, prover
   messages and challenges. A differential KAT runs it on transcripts produced by the Rust
   prover (honest and tampered) and checks that its verdict equals `verify_deferring`'s. That
   is the refinement evidence for the model.
2. `zerocheck_sound`, `logup_gkr_sound`, `bus_balance_sound`, each as a counting bound on
   its own challenges.
3. `piop_sound` as their union bound, composed with `Sat`'s definition.
4. The hiding mode (`verify_zk`): Libra masking adds `rho` (the masked claim `F + rho G`) and
   the blinded inverse check `(1 - z0)(1 - z1)(q psi - 1) = 0`; the same structure plus these
   terms.
5. Teeth: a verifier missing each step (no `gamma` batching, no leaf check, no balance check)
   has a concrete accepting run on an unsatisfying `C`.

## State (2026-11-30, through 41800b0) and continuation

### Done

- `Dsig.Piop.PiopVerifier.verify`: `verify_deferring` over a `CanonicalDescriptor`, written once
  against a channel. `interactive P` is the channel of the theorems: message `k` is `P pre k`
  for the challenges `pre` drawn before it. `Dsig.Piop.PiopFs.fsChan` is the Rust `Reader` and
  `Transcript` (TurboSHAKE256 duplex, framed absorbs, rejection-sampled `Ext5` challenges,
  `bind_statement`), used only by the KAT.
- `Dsig.Piop.Ext5Inv`: `LawfulField Ext5`, `inv a = a^(p^5 - 2)`.
- Differential KAT: `crates/dsig-piop/tests/piop_verifier_kat.rs` writes
  `lean/Dsig/Piop/PiopKatData.lean` (honest, unsatisfying and tampered proofs of `kripke_box`
  and `detvpa_json`, with the Rust verdict: the rejection reason with its table or bus, or every
  claim's table, column and value); `lean/Dsig/Piop/PiopKat.lean` decodes each descriptor with
  `decodeDescriptorBytes`, runs `verify` on the Fiat-Shamir channel over the proof bytes, and
  `#guard`s that every verdict is the Rust one.
- `Dsig.Piop.PiopSound.zerocheck_sound` (step 2, zerocheck): if some gate of table `ti` is
  nonzero on some row of the true columns, the zerocheck's `1 + 2n` challenges on which it
  accepts with its claims holding on `C` are at most
  `(G - 1) + n + n · deg` out of `|S|` (count form: `· |S| ≤ … · |S|^(1+2n)`), any prover, any
  prefix. `G` gates, `n = log_rows`, `deg = max gate degree + 1`.
- `zerocheck_hbad_of_not_polyGateSat`: a gate `polyGateSat` rejects (on a table that exists, no
  deferred columns) gives `zerocheck_sound`'s hypothesis. `FpHom` holds for `ext5Base` and `id`.
- `Dsig.Piop.PiopSoundTeeth`: hypotheses inhabited on a toy descriptor (honest run accepts,
  bad column satisfies `hbad`), the final-check tooth, and the claims tooth.
- `Dsig.Piop.PiopSoundRun` (item 1, done): every phase on the interactive channel consumes a
  static number of challenges and messages and keeps `pre ++ rest` fixed (`Adv`, `zcC`/`zcM`,
  `gkrC`/`gkrM`, `mapM'_adv`, `mapM'_mid`); `numChallenges d = 2 + Σ_zc (1 + 2n) + Σ_gkr gkrC`.
  `runGood_zc` places the zerocheck of `ti` at offset `2 + Σ_{l1} zcC`; `count_middle` bounds a
  middle segment. `verify_gate_sound`: a gate nonzero on a row of `C` bounds the runs of
  `verify` that accept with all claims holding on `C` by `(G - 1) + n + n · deg` of `|S|`
  (`· |S| ≤ … · |S|^numChallenges d`); `verify_gate_sound_of_not_polyGateSat` from `Sat`'s gate
  clause (no deferred columns).
- `Dsig.Piop.PiopSoundGkr` (item 2, done for one table): the tree `up`/`upN` (node `x` from
  children `2x`, `2x + 1`, cleared fraction addition `comb`), `trueCl`; `cubeSum_layerTerms`,
  `evalMle_layerTerms`, `line_valsAll`, `batch_count` (`2K - 1`), `line_count` (`1`);
  `gkrLayers_sound` (`Σ_{m'} (2K + 3m')`); `clOf_leaf` (affine terms); `gkrAcc_layers`;
  `gkrV_sound`: if the roots of the top message differ from `trueRoots` of the true leaves
  (`leafTab`: numerator and `alpha - Σ beta^j tuple_j` on rows of `C`), the accepting runs with
  claims holding are at most `1 + Σ_{m=1}^{n-1} (2K + 3m)` of `|S|` over the table's `gkrC`
  challenges, any prover, any prefix. Hypotheses `1 ≤ n` and `TermAffine` (validateDescriptor).
- `Dsig.Piop.PiopSoundBus` (item 3, the counting half): `upN_frac`, `fracFold_frac` (balance on
  true roots = no pole and `Σ w / (alpha - c) = 0`), `frac_distinct_count`, `regroup`,
  `logup_count`: rows of one arity `A` with some tuple of nonzero total weight give at most
  `(M (A - 1) + M - 1) · |S|` pairs `(alpha, beta)` with the balance event.

- `Dsig.Piop.PiopSoundBal` (items 2-3 of the earlier list): `runGood_bal`: in a `RunGood` run,
  if no GKR table with a term of bus `bi` has false top roots (`BusBad` false), the bus's rows
  (`busRows`: numerator and tuple of each term on each row of `colTab`) satisfy `BalEvent` at
  `u[0]`, `u[1]`. `rootOf` returns each term's own table's root or `(0, 0)`, and a zero
  denominator fails the balance (`mapM'_mem`, `gkrV_rs`, `mem_termsOf`, `balance_ok_of`,
  `bal_of_fold`). `verify_bus_sound`: rows of one arity `A` with a tuple of nonzero total
  weight bound the runs by `busGkrErr d bi + M (A - 1) + M - 1` (union of `verify_gkr_sound` over
  the bus's tables and `logup_count` through `bal_count`).
- `Dsig.Piop.PiopSoundSat`: `admissible_of_validate` (`validateDescriptor d = .ok ()` gives
  `Admissible d`: log-rows 1..24, gate degree <= 8 on resolved tables, resolved bus tables,
  affine unit-numerator selectors and multiplicities, equal arities, 1..64 LinMem push/pop
  terms; proved through the elaborated `for` loops), and from it `hN`, `hdeg`, `termAffine`.
  `unit_value`: gates holding, a unit numerator is 0 or 1 on every row. `logup_hyps`,
  `before_hyps`, `linmem_hyps`: a failing bus clause, gates holding, gives
  `verify_bus_sound`'s hypotheses on that bus (no deferred columns); LinMem through
  `lmEntries_weight` (pushes - pops) and the bound `64 · 2^24 < p`.
  **`piop_sound`**: `FpHom ι`, `validateDescriptor d = .ok ()`, `S.Nodup`, `¬ Sat d pub C` give
  `#{u ∈ S^numChallenges d | RunGood … C [] u} · |S| ≤ piopErr d · |S|^numChallenges d`, any
  prover; `piopErr d = max (max_zc gateErr) (max_bus busErr)`. `piop_extract` is the
  contrapositive (`Sat d pub C` from too many good runs). Axioms: propext, choice, Quot.sound.
- `Dsig.Piop.PiopSoundBusTeeth`: on `toyBus` (one LogUp pull, Fp61, `id`) the hypotheses are
  inhabited (`toyBus_valid`, `toyBus_honest_runGood`, `toyBus_bad_unsat`, `piopErr = 5`), and the
  teeth `tooth_gkr_leaf` (no leaf check: fake balanced roots accepted on unsatisfying tables)
  and `tooth_balance` (no balance check: honest GKR accepted on unsatisfying tables), each
  rejected by `verify`.

### Open, in order

1. **Deferred columns: done** (`piop_sound_deferred`): for any deferred list the statement is
   `¬ Sat d (pubWith d pub C deferred) C`, `pub` with the deferred columns read from `C` (the
   extracted witness covers them; the caller binds them to their commitment). The true columns
   with deferred columns are `pubWith`'s without (`colTab_deferred`, from distinct table and
   column names, `names_of_validate`); a list `deferredOk` rejects gives no accepting run. No
   inhabitation lemma for a deferred run yet (the KAT has accepting deferred cases).
2. **KAT gaps.** Deferred columns and LinMem are now in the KAT (025365d: `box_deferred` honest
   and tampered, `box_deferred_order`, `box_deferred_committed`, `box_deferred_other`, `umem`,
   `umem_time_travel`, `umem_bad_final`); the Lean `initState` binds the deferred list as
   `bind_statement` does. `ZeroDenominator` is not reachable from an honest or tampered proof
   of an existing witness (the balance check sees true roots unless the leaf evaluations are
   forged after `mu`, which needs a prover that re-derives the transcript); `balance_zero_root`
   checks the Lean branch only. The Lean side of the regenerated KAT passed on a box at 3be874d
   (`lake env lean Dsig/Piop/PiopKat.lean`: every `#guard` holds, 64 cases, 17 min, 0.5 GB). A
   forging prover in the Rust test (fake leaf tree with a zero denominator, evaluations chosen
   after `mu`) would make `ZeroDenominator` differential (open).
   **Model gap since d668ed7:** `verify_deferring` now runs eval checks (`plan.evals`: `rho`, the
   check weights, a degree-2 sum-check per eval table, `EvalCheck`), and `Verifier.verify` does
   not. On descriptors without `evalChecks` nothing changed (no draws); on one with them the model
   is not the Rust verifier, and `piop_sound` (about `Sat`, which ignores `evalChecks`) says
   nothing about `SatEval`. Modelling them is open.
3. **Hiding mode** (`verify_zk`): in progress. `zk.rs` now splits `verify_zk` into its PIOP half
   (`verify_zk_piop`: shape, transcript, the masked sum-checks and their final checks, returning
   the logical claims `ZkClaims`: on each committed `C^`, on each Libra slot, on each `psi` limb)
   and the WHIR openings, which map those claims onto the batch and `psi` layouts as before; no
   protocol change. `verify_zk_unopened` (doc-hidden) exposes the PIOP half for the KAT. Lean:
   `Dsig.Piop.ZkVerifier.verifyZk` (`PiopZkVerifier.lean`) over a channel `ZChan`
   (`zInteractive` for the theorems), `Dsig.Piop.PiopZkFs` (`from_bytes` on the proof up to its
   openings, the up-front shape checks, the transcript), and the differential KAT
   `piop_zk_verifier_kat.rs` / `PiopZkKat.lean`. The WHIR changes of explore-pcs (pinned fold
   plans, paired openings) are all in the openings and do not touch the model; the eval checks of
   d668ed7 are refused by the model (`.unmodelled`). **Pending:** the KAT run on a box.
4. **PCS composition**: `ClaimsOk` is discharged by the commitment scheme's opening soundness
   (WHIR / binary PCS); the corollary composing it is not stated.

## The hiding mode (`verify_zk`), design

`verify_zk` is a different protocol from `verify_deferring`, not `verify` plus masks: there is
no GKR. Read at 3aebd95 (`zk.rs:1316`):

1. Statement binding; the batch WHIR commitment absorbed; `alpha`, `beta` (as in `verify`);
   the `psi` commitment (blinded denominator inverses, five base-field limbs per term).
2. Per zerocheck table (`m = n + 2` rounds over `(x, z0, z1)`): `gamma` powers, `tau`
   (`m` values), a Libra-masked sum-check (`replay_masked_sumcheck`: the prover sends
   `S_G`, the verifier draws `rho`, the claim starts at `rho S_G`, rounds of `d_zk` values with
   the value at `1` derived, `d_zk = 2^ell - 1 >= raw_deg`), the mask evaluations
   `g_i(r_i)` (each a WHIR claim on the Libra block), then
   `F(r) = claim - rho Σ g_i(r_i)` against `eq(tau, r) (1 - z0)(1 - z1) Σ gamma^j gate_j(evals)`;
   committed evaluations are claims on the blinded columns `C^(x, z0, z1)`, public and
   preprocessed ones are their MLE times `(1 - z0)(1 - z1)`.
3. Per bus table: the inverse check, a masked zerocheck of
   `eq(tau, ·)(1 - z0)(1 - z1) Σ_k iota^k (den_k psi_k - 1)` (`iota` powers over the table's
   terms, `raw_deg = 4`), with `psi` evaluations as WHIR claims on the `psi` commitment.
4. The channel check: one masked sum-check over `n_max + 2` variables of
   `(1 - z0)(1 - z1) Σ_b lambda^b Σ_{terms of b} 2^{-(n_max - n_t)} num · psi` against `0`
   (`raw_deg = 3`; the replication factor makes each row of a smaller table count once).
5. The batched WHIR opening and the `psi` opening (the PCS: `ClaimsOk` on `C^`, `psi^` and
   the Libra masks).

Statement (target): for a validated `d`, a ring embedding, and the committed oracles as the
extracted witness (`C^` with `C^(x, 0, 0) = C(x)`, `psi^`, the Libra masks `G`), if
`¬ Sat d pub C` then the runs of the Lean `verifyZk` that accept with every WHIR claim holding
on those oracles number at most `zkErr d` of `|S|`, any prover. With the plain theorems as
the template:

- masked sum-check soundness: if `Σ_cube F ≠ 0` then `Σ_cube (F + rho G) ≠ rho S_G` except for
  one `rho` (a linear equation in `rho`; `rho` is drawn after `S_G`), and then the usual
  sum-check count with degree `d_zk` per round, the mask claims holding (`sumcheck_sound_terms`
  on `F + rho G`, the unmasking `libra::unmask` an identity given true `g_i(r_i)`);
- zerocheck on the slice: the cube sum of `eq(tau, ·)(1 - z0)(1 - z1) g(C^)` is the
  `z = 0` slice's, so `zerocheck_sound`'s argument applies with `n + 2` variables and the true
  columns `C^(·, 0, 0) = C`; error `(G - 1) + (n + 2) + 1 + (n + 2) d_zk`;
- inverse check: the same with `iota` over the terms: off a `K - 1 + (n + 2) + 1 + (n + 2) d_zk`
  event, `den_k(x) psi_k(x, 0, 0) = 1` on every row, so no denominator vanishes and
  `psi = 1 / den` on the slice;
- channel check: off a `(B - 1) + 1 + (n_max + 2) d_zk` event (`lambda` over the `B` buses),
  every bus has `Σ_rows num / den = 0`, which is `BalEvent` on the bus's rows at `(alpha, beta)`:
  `logup_count` and the bus clauses of `Sat` (`PiopSoundSat` sections 5-7) apply unchanged;
- `zkErr d`: the larger of the gate case and the bus case (inverse and channel and
  `logup_count`), as `piopErr`.

Steps: (a) the Lean `verifyZk` against a channel, with the interactive channel and a
Fiat-Shamir channel over `ZkPiopProof` bytes; (b) its differential KAT against `verify_zk`
(honest proofs from `prove_zk` with a fixed `XofRng` seed, tampered ones); (c) the masked
sum-check lemma; (d) the three phase theorems and their placement in the run (as
`PiopSoundRun`); (e) `piop_zk_sound` from `PiopSoundSat`'s bus clauses; (f) teeth: no `rho`
(a prover that knows `G` before `rho` fakes a nonzero sum), no inverse check, no channel
check, no `(1 - z0)(1 - z1)` factor (a blinded copy off the slice satisfies the gates).

### Hiding mode: state and continuation (2026-11-30)

Done:
- (a) `Dsig.Piop.ZkVerifier.verifyZk` (b97f70b), `PiopZkFs`, the Rust split
  (`verify_zk_piop` / `verify_zk_unopened`). (b) the KAT harness; its data file is written on a
  box (`DSIG_WRITE_PIOP_ZK_KAT=1 cargo test -p dsig-piop --test piop_zk_verifier_kat`) and
  checked with `lake env lean Dsig/Piop/PiopZkKat.lean`.
- (c) `Dsig.Piop.ZkSound.masked_sumcheck_sound` (a49ed1b).
- (d, gate part) `zk_zerocheck_sound`, `zk_hbad_of_not_polyGateSat` (45a80c8): one table's
  masked zerocheck, any prefix and first Libra slot, bound `(G - 1) + m + (1 + m d_zk)`,
  `m = n + 2`. The extracted witness is `Chat` (blinded committed columns, `Sat d pub Chat`
  reads its slice), `Gc` (Libra cells), `Psi` (inverse limbs); `ZkClaimsOk` is what the
  openings must give.

Next, in order:
1. Inverse check (`invZ`): terms `slice · eq(tau, ·) · Σ_k iota^k (den_k psi_k - 1)` with
   `den_k = alpha - Σ_j beta^j tuple_j(C^)` (affine, `TermAffine`) and `psi_k` the combined
   limb table `Σ_l limb_l Psi(term, l, ·)`; per-variable degree 4 (`raw_deg = 4`, `d_zk = 7`).
   Conclusion off `(K - 1) + m + (1 + 7 m)`: `den_k(x) psi_k(x, 0, 0) = 1` on every row of the
   slice (so no denominator vanishes and `psi_k = 1/den_k` there). Same shape as
   `zk_zerocheck_sound` with `iota` for `gamma` and the constant term `-1`.
2. Channel check (`channelZ`): one masked sum-check over `n_max + 2` variables. A table with
   `n_t < n_max` reads `(x[..n_t], z)`; its factor tables over `n_max + 2` variables are
   `T(lo + 2^n_t z)` replicated over the middle bits, whose extension at `r` is
   `mle T (r[..n_t] ++ zeta)` (`mle_append` plus independence of the middle variables), and
   the cube sum counts each row `2^(n_max - n_t)` times, cancelled by `invRep`. With the
   inverse checks passed (`psi = 1/den` on the slice), `masked_sumcheck_sound` with `D = 3`
   gives, off `1 + 3 (n_max + 2)`, `Σ_b lambda^b Σ_rows num/den = 0`; off `B - 1` values of
   `lambda` every bus is balanced, which is `BalEvent` at `(alpha, beta)`, and `logup_count`
   plus `PiopSoundSat`'s bus clauses apply.
3. Placement (`PiopSoundRun`'s `Adv`/`mapM'_mid` for `mapZ`), the run predicate
   `RunGoodZk u := verifyZk … (zInteractive P) … = .ok cls ∧ ZkClaimsOk … cls`, and
   `piop_zk_sound : validateDescriptor d = .ok () → d.evalChecks = [] → ¬ Sat d pub Chat →
   #{u | RunGoodZk} · |S| ≤ zkErr d · |S|^numChallengesZk d`.
4. Teeth: (i) Libra values unbound (`MaskedGood` without the mask claims: the prover picks
   `Σ g_i(r_i) = (reduced - F(r)) / rho` after `r`, so every run with `rho ≠ 0` passes);
   (ii) `rho` drawn before `S_G` (`S_G := Σ_cube G + Σ_cube F / rho` makes the claim true and
   the honest rounds pass); (iii) no inverse check (the channel check alone accepts `psi` with
   `Σ num psi = 0` on an unbalanced bus, on `toyBus`); (iv) no slice factor.
5. Eval checks: `verifyZk` refuses descriptors with `evalChecks` (`.unmodelled`); modelling the
   extra channel groups (`eval_channel_weights`) is open, in both modes.

### PCS composition (statement only; not started)

`ZkClaimsOk` (hiding) and `ClaimsOk` (plain) are what the commitment scheme's openings
establish. The composition is a separate theorem over the joint challenge space of the PIOP
(`S^numChallenges`) and the opening (`S'^nw`), with the opening's extractor `Ext` reading the
committed oracles from the commitments:

```
theorem piop_zk_pcs_sound (hval) (hev : d.evalChecks = []) (hS hS') :
    #{(u, w) | RunAcceptsZk … u ∧ whirVerify (claimsOnLayout (verifyZk … u)) w ∧
               ¬ Sat d pub (Ext cm).Chat} · |S| · |S'|
      ≤ zkErr d · |S|^nc · |S'|^nw + whirErr · |S|^nc · |S'|^nw
```

where `claimsOnLayout` maps each logical claim onto the batch (`BatchLayout::point`,
`Dsig.Piop.Batch.mle_batchPoint`), the Libra claims through `limb_mask_opening_point` and the
Kronecker constant `c` (`libra_claim`: the batch claim `c · g(r)` at that point is exactly
`libraEval`), and the `psi` claims through the `psi` layout; and `whirErr` is the opening's
soundness error for its extractor (WHIR's list-decoding / unique-decoding bound in
`DsigReal.WhirJohnson` / `WhirUD`). The plain mode is the same with `ClaimsOk` and the plain
layout.
