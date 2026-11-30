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

### Open, in order

1. **Whole-run composition of `zerocheck_sound`.** Needed: each interactive phase consumes a
   static number of challenges (`draw` 1, `drawN n` n, `sumcheckV` rounds, `readEvals` 0,
   `zerocheckV` `1 + 2n`, `gkrLayers`/`gkrV` `1 + Σ_{m=1}^{n-1} (m + 2)`, `mapM'` the sum) and
   keeps `pre ++ rest` fixed, so the zerocheck of `ti` starts at `pre = u.take o_ti` with
   `o_ti = 2 + Σ_{zc tables before ti} (1 + 2 n)`; the message index there is any value, which
   `zerocheck_sound` already allows. Then a count lemma for a predicate on the middle segment
   whose value depends on the suffix only through `more` (sum over suffixes, each bounded by
   `zerocheck_sound` with that `more`). Result: the gate clause of `piop_sound`.
2. **`logup_gkr_sound`.** Per layer `m`: `lambda` batching (`2K - 1` roots), the degree-3
   sum-check on `m` variables (`3m`, terms `eq · p q` products, `sumcheck_sound_terms_rust`),
   the line at `mu` (1 root); the top `mu_0` (1). The leaf check needs the extension of an
   affine expression of columns to be the affine expression of the extensions (the loader and
   `validateDescriptor` force degree `≤ 1`). Per table: `1 + Σ_{m=1}^{n-1} (2K + 3m)`.
3. **`bus_balance_sound` and the bus clauses of `Sat`.** The tree root of a term is its
   fractional sum (cleared: `Q = Π q`, `P = Q Σ p/q`). For a bus whose per-tuple weights are
   not all zero: `beta` collisions of the compressed tuple, at most `N (arity - 1)` over the
   bus's `N` rows; then `Σ_c w_c Π_{c' ≠ c} (alpha - c')` is a nonzero polynomial of degree
   `< N` (the `polySkip` machinery of `TwistNodes`), at most `N - 1` roots. Sat: LogUp and
   Before need the per-tuple sums (`tupleWeightSum`) and selector booleanity (from the gates,
   `isUnitNumerator`); LinMem needs the counts below `p` (`64 · 2^24 < p`).
4. **`piop_sound`.** `¬ Sat d pub C` splits into a failing gate (item 1) or, all gates holding,
   a failing bus (items 2 and 3, the bus's tables' GKRs plus `alpha`/`beta`). Numerator: the
   maximum over the cases, at most
   `max_ti (G_ti - 1 + n_ti + n_ti deg_ti)` and
   `max_b (N_b (arity_b - 1) + N_b - 1 + Σ_{ti in b} (1 + Σ_{m<n_ti} (2 K_ti + 3m)))`.
5. **Hiding mode** (`verify_zk`): not started.
6. **Teeth for items 2 and 3**: a verifier without the GKR leaf check, and one without the
   balance check, each with a concrete accepting run on an unsatisfying `C`.
7. **KAT gaps**: no deferred columns (`verify_deferring` with a nonempty list) and no LinMem
   fixture (the `umem_rw` witness builder lives in `tests/dfa_and_umem.rs`).
