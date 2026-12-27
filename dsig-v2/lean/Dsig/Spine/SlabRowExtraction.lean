import Dsig.Spine.UniformZkVerifySound

/-! # Extracting the rows at a fixed trace

Use the interactive experiments in `UniformZkVerifySound`. All four
tests refer to the same trace. Each sum-check must cover its whole
domain, including the unrolled blocks and the 64 bits per AND row.
The final evaluations here use the trace itself. This layer makes no
claim about decoding a byte proof or authenticating the trace.
-/

namespace Dsig.Spine.UniformZkVerifySound

open Dsig.BinField Dsig.Piop Dsig.Piop.Twist CommRingOps
open Dsig.Compiler.SlabCircuit

set_option autoImplicit false
set_option exponentiation.threshold 1024

/-- Dimensions and prover messages for the three row reductions. -/
structure RowProvers where
  rowVars : Nat
  mulVars : Nat
  shoutVars : Nat
  andP : List E → List E → UniPoly E
  mulP : List E → List E → UniPoly E
  shoutP : List E → List E → UniPoly E

noncomputable def aboveRowBound (n err : Nat) (ok : List E → List E → Bool) : Bool :=
  let st := tuples BinExt320.elems n
  let pairs := coinPairs st st
  decide (err * pairs.length < (pairs.filter fun p => ok p.1 p.2).length * 2 ^ 320)

/-- Exceed the public polynomial's root bound and the separate zero-check
and sum-check bounds for AND, integer multiplication and lookup rows. -/
noncomputable def rowCounts (c : SlabCircuit) (pubIo : List (BitVec 64)) (w : Nat → BitVec 64)
    (p : RowProvers) : Bool :=
  decide (pubIo.length = c.pubIoWords.length ∧ c.allAndRows.length ≤ 2 ^ p.rowVars ∧
    c.mulRows.length ≤ 2 ^ p.mulVars ∧ shoutCheckCount c ≤ 2 ^ p.shoutVars) &&
  decide (pubIo.length * 64 - 1 <
    (BinExt320.elems.filter fun γ => decide (pubIoPoly c pubIo w γ = zero)).length) &&
  aboveRowBound (p.rowVars + 6) (4 * (p.rowVars + 6)) (andSumcheckAccepts c w p.andP) &&
  aboveRowBound p.mulVars (3 * p.mulVars) (mulSumcheckAccepts c w p.mulP) &&
  aboveRowBound p.shoutVars (3 * p.shoutVars) (shoutSumcheckAccepts c w p.shoutP)

theorem sat_of_row_counts {c : SlabCircuit} {pubIo : List (BitVec 64)} {w : Nat → BitVec 64}
    {p : RowProvers} (h : rowCounts c pubIo w p = true) : c.Sat pubIo w := by
  simp only [rowCounts, aboveRowBound, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨len, ha, hm, hs⟩, pins⟩, a⟩, m⟩, s⟩ := h
  refine ⟨len, ?_, ?_, ?_, ?_⟩
  · exact Classical.byContradiction fun bad =>
      Nat.not_le.mpr pins (pubIoPoly_roots_le c pubIo len w bad)
  · exact Classical.byContradiction fun bad =>
      Nat.not_le.mpr a (andRow_zerocheck_sumcheck_sound c w _ ha bad p.andP)
  · exact Classical.byContradiction fun bad =>
      Nat.not_le.mpr m (mulRow_zerocheck_sumcheck_sound c w _ hm bad p.mulP)
  · exact Classical.byContradiction fun bad =>
      Nat.not_le.mpr s (shoutRead_zerocheck_sumcheck_sound c w _ hs bad p.shoutP)

#assert_std_axioms sat_of_row_counts

end Dsig.Spine.UniformZkVerifySound
