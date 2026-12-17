import Dsig.Bls12381.Residue

/-!
# `Dsig.Bls12381.Statement` — the aggregate statement a BLS circuit is proved against

`AggregateStatement msg keys sig pks S` is `blsVerify msg keys sig = true` unfolded into the facts
a circuit over `Fin p` establishes one by one, with the final exponentiation replaced by the
residue relation (`Dsig.Bls12381.Residue`):

* `keys` decode (ZCash compressed `G1`) to `pks`, and `sig` (compressed `G2`) to `S`;
* there is at least one key, every key is in `G1` and is not the identity, `S ∈ G2`;
* the sum `aggregate pks` is not the identity;
* the product of the Miller loops `millerLoop apk (hashToG2 msg DST) * millerLoop (-g1) S` has a
  residue witness: `c * c' = 1` and `f * ι W = c ^ λ` with `W ∈ Fp6`.

`blsVerify_of_statement` is the direction a circuit's soundness theorem instantiates: a trace that
satisfies the circuit yields `pks`, `S` and the witness, and the circuit's checks give each field.
`blsVerify_iff` shows nothing is lost: `blsVerify` accepts exactly when such `pks`, `S` exist
(by `residue_exists`).
-/

namespace Dsig.Bls12381

set_option autoImplicit false

/-- `blsVerify msg keys sig = true`, field by field, with the residue relation for the final
exponentiation. -/
structure AggregateStatement (msg : List UInt8) (keys : List (List UInt8)) (sig : List UInt8)
    (pks : List (Pt Fp)) (S : Pt Fp2) : Prop where
  keys_decode : keys.mapM decodeG1 = some pks
  sig_decodes : decodeG2 sig = some S
  nonempty : keys ≠ []
  keys_in_g1 : ∀ P ∈ pks, P ≠ .inf ∧ InG1 P
  sig_in_g2 : InG2 S
  aggregate_ne : aggregate pks ≠ .inf
  residue : Residue (millerLoop (aggregate pks) (hashToG2 msg dstPop) * millerLoop (Pt.neg g1) S)

/-- `blsVerify` accepts exactly when the aggregate statement holds for the decoded keys and
signature. -/
theorem blsVerify_iff (msg : List UInt8) (keys : List (List UInt8)) (sig : List UInt8) :
    blsVerify msg keys sig = true ↔ ∃ pks S, AggregateStatement msg keys sig pks S := by
  unfold blsVerify
  constructor
  · intro h
    split at h
    · next pks S hk hs =>
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true,
        bne_iff_ne, ne_eq, decide_eq_true_eq, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨hne, hall⟩, hS⟩, hagg⟩, hfe⟩ := h
      exact ⟨pks, S, hk, hs, hne, hall, hS, hagg, residue_exists hfe⟩
    · simp at h
  · rintro ⟨pks, S, hst⟩
    rw [hst.keys_decode, hst.sig_decodes]
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true,
      bne_iff_ne, ne_eq, decide_eq_true_eq, beq_iff_eq]
    exact ⟨⟨⟨⟨hst.nonempty, hst.keys_in_g1⟩, hst.sig_in_g2⟩, hst.aggregate_ne⟩,
      (finalExp_eq_one_iff _).2 hst.residue⟩

/-- **The aggregate statement implies acceptance.** For every message, key list and signature: if
the keys and the signature decode to `pks` and `S` satisfying the aggregate statement (subgroup
checks, a nonzero aggregate, and a residue witness for the Miller-loop product), then
`blsVerify msg keys sig = true`. -/
theorem blsVerify_of_statement {msg : List UInt8} {keys : List (List UInt8)} {sig : List UInt8}
    {pks : List (Pt Fp)} {S : Pt Fp2} (h : AggregateStatement msg keys sig pks S) :
    blsVerify msg keys sig = true :=
  (blsVerify_iff msg keys sig).2 ⟨pks, S, h⟩

/-- The same with the residue witness given explicitly, as a circuit supplies it. -/
theorem blsVerify_of_witness {msg : List UInt8} {keys : List (List UInt8)} {sig : List UInt8}
    {pks : List (Pt Fp)} {S : Pt Fp2} {c c' : Fp12} {W : Fp6}
    (hk : keys.mapM decodeG1 = some pks) (hs : decodeG2 sig = some S) (hne : keys ≠ [])
    (hg1 : ∀ P ∈ pks, P ≠ .inf ∧ InG1 P) (hg2 : InG2 S) (hagg : aggregate pks ≠ .inf)
    (hw : ResidueWitness
      (millerLoop (aggregate pks) (hashToG2 msg dstPop) * millerLoop (Pt.neg g1) S) c c' W) :
    blsVerify msg keys sig = true :=
  blsVerify_of_statement ⟨hk, hs, hne, hg1, hg2, hagg, ⟨c, c', W, hw⟩⟩

end Dsig.Bls12381
