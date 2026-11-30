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

## State (2026-11-30) and continuation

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

### Open, in order

1. **Whole-run GKR placement: done** (`runGood_gkr`, `verify_gkr_sound` in `PiopSoundGkr`):
   for `gkrTables d = l1 ++ ti :: l2` the GKR runs at `gkrOff d l1 = 2 + Σ_zc zcC + Σ_{l1}
   gkrC` with `alpha`, `beta` the first two challenges, and the runs that accept with claims
   holding while `ti`'s top roots are not `trueRoots` are at most `1 + Σ (2K + 3m)` of `|S|`.
2. **Balance on true roots.** If every GKR table's top message has true roots, `rootOf bi k` is
   `upN (leafTab (bi, k)) n 0` (the term's table is in `gkrTables` when it exists), so the
   balance passing gives `BalEvent` on the bus's rows `(num(x), tuple(x))` over its terms
   (`upN_frac`, `fracFold_frac`). `logup_count` is over the first two challenges, which needs
   the event as a predicate on `u.take 2` (the other challenges only enter through the GKRs).
3. **The bus clauses of `Sat`.** `tupleW` of the ι-embedded rows nonzero from a failing
   `logupPullSat` / `beforeBoundSat` per-tuple check (`tupleWeightSum src τ ≠ tupleWeightSum
   tgt τ`, the target numerator is `neg mult`), or `linmemBusSat` (push and pop counts differ;
   below `p` since `64 · 2^24 < p`); selector/multiplicity booleanity from the gates
   (`isUnitNumerator`, so the case "all gates hold"): a `linmemTermCollect = none` or a
   `wt ∉ {0, 1}` failure of `logupPullSat` has no tuple imbalance and must be routed to
   `verify_gate_sound` through the booleanity gate; arity equal within a bus
   (validateDescriptor); `ι` injective so an `Fp61` sum nonzero stays nonzero.
4. **`piop_sound`.** `¬ Sat` splits into a failing gate (`verify_gate_sound_of_not_polyGateSat`)
   or, gates holding, a failing bus: union of the bus's tables' `gkrV_sound` bounds and
   `logup_count`. Numerator, the maximum of
   `max_ti (G_ti - 1 + n_ti + n_ti deg_ti)` and
   `max_b (N_b (A_b - 1) + N_b - 1 + Σ_{ti in b} (1 + Σ_{m=1}^{n_ti - 1} (2 K_ti + 3m)))`,
   `N_b` the bus's rows (`Σ_{terms} 2^n`). Also the validation interface: lemmas from
   `validateDescriptor d = .ok ()` to `hN`, `haff`, `hdeg`, equal arity and booleanity, so the
   final statement takes one admissibility hypothesis.
5. **Hiding mode** (`verify_zk`): not started.
6. **Teeth for items 2 and 3**: a verifier without the GKR leaf check, and one without the
   balance check, each with a concrete accepting run on an unsatisfying `C`.
7. **KAT gaps**: no deferred columns (`verify_deferring` with a nonempty list) and no LinMem
   fixture (the `umem_rw` witness builder lives in `tests/dfa_and_umem.rs`).
