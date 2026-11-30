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
