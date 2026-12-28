import Dsig.Sheetpan.OpeningSound
import Dsig.Sheetpan.FiberReading
import Dsig.Spine.BinPcsVerify

/-!
# `Dsig.Sheetpan.ClaimGo`: the rounds of `Opening.rounds` are the verifier's `claimGo`

`BinPcsVerify.claimGo` takes the sum-check's claim through its rounds: in a fold
round `q(a) + b e(a)` with `q = c0 + (claim + c2) X + c2 X^2` and `e = e0 + e1 X`,
after that `q(a)`. `claimGo_sentAll`: that is `ForestSound.sentAll` of the rounds
`(foldC0 c0 e0 e1 a b, c2, a)`, then `(c0, c2, a)`, which `Opening.rounds`
computes (`OpeningSound.rounds_claim`).
-/

namespace Dsig.Sheetpan.ClaimGo

open Lean.Grind
open Dsig.BinField Dsig.Piop
open Dsig.Spine (affNext)
open Dsig.Spine.BinPcsVerify (claimGo qOf eOf ProofAt)
open Dsig.Sheetpan.ForestSound (sent sentAll)
open Dsig.Sheetpan.OpeningSound (foldC0)
open Dsig.Sheetpan.FibersSound (E instE)

set_option autoImplicit false

attribute [local instance] instE

/-- Round `i` of a proof at coins `x`: what `claimGo` does to the claim, as a round of `sentAll`. -/
def round (pf : ProofAt E) (tf : Nat) (x : (E × E) × Nat) : E × E × E :=
  let (c0, c2) := pf.sumcheck.getD x.2 (CommRingOps.zero, CommRingOps.zero)
  let (e0, e1) := pf.terms.getD x.2 (CommRingOps.zero, CommRingOps.zero)
  (if x.2 < tf then foldC0 c0 e0 e1 x.1.1 x.1.2 else c0, c2, x.1.1)

theorem step (pf : ProofAt E) (tf i : Nat) (c : E) (x : E × E) :
    affNext (decide (i < tf)) (qOf c (pf.sumcheck.getD i (CommRingOps.zero, CommRingOps.zero))) (eOf (pf.terms.getD i (CommRingOps.zero, CommRingOps.zero))) x.1 x.2 =
      sent c (round pf tf (x, i)).1 (round pf tf (x, i)).2.1 (round pf tf (x, i)).2.2 := by
  simp only [round]
  generalize pf.sumcheck.getD i (CommRingOps.zero, CommRingOps.zero) = s
  generalize pf.terms.getD i (CommRingOps.zero, CommRingOps.zero) = e
  obtain ⟨c0, c2⟩ := s
  obtain ⟨e0, e1⟩ := e
  obtain ⟨a, b⟩ := x
  have hadd : ∀ y z : E, CommRingOps.add y z = y + z := fun _ _ => rfl
  have hmul : ∀ y z : E, CommRingOps.mul y z = y * z := fun _ _ => rfl
  have hzero : (CommRingOps.zero : E) = 0 := rfl
  simp only [affNext, qOf, eOf, UniPoly.eval, UniPoly.evalCoeffs, sent, foldC0, hadd, hmul, hzero]
  by_cases h : i < tf
  · simp only [h, decide_true, ite_true]; grind
  · simp only [h, decide_false, Bool.false_eq_true, ite_false]; grind

/-- **`claimGo` is `sentAll` of the proof's rounds.** -/
theorem claimGo_sentAll (pf : ProofAt E) (tf : Nat) : ∀ (rs : List (E × E)) (i : Nat) (c : E),
    claimGo pf tf i c rs = sentAll c ((rs.zipIdx i).map (round pf tf))
  | [], _, _ => rfl
  | x :: xs, i, c => by
    rw [claimGo, claimGo_sentAll pf tf xs (i + 1), step, List.zipIdx_cons, List.map_cons]
    rfl

#assert_std_axioms claimGo_sentAll

end Dsig.Sheetpan.ClaimGo
