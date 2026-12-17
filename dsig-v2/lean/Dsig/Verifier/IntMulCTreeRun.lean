import Dsig.Verifier.IntMulCRun

/-! # The compiled batched tree reduction runs `batchTreeRed`

`Dsig.Verifier.IntMulC.layer` is layer `l` of a batched tree GKR over the token: `β` and its
powers, the batched claim, the cubic rounds, the children, the check `c' = eq(p, y*) Σ β^t a_t b_t`,
the line challenge `λ`, and the next state. `Dsig.Spine.IntMulSound.Trees.layer` is the same layer
as a composition of reductions.

* `layer_run`: on the challenges `β :: rs ++ [λ]` the reduction `Trees.layer` runs the children's
  check on the rounds' last claim and then the next state (`Trees.check`, `Trees.next`).
-/

namespace Dsig.Verifier.IntMulCTreeRun

open Dsig.Spine.IntMulSound Dsig.Piop CommRingOps LawfulCommRing
open Dsig.Verifier.IntMulCSound Dsig.Verifier.IntMulCRun

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {F : Type} [LawfulIntegralDomain F] [DecidableEq F]

/-- **A layer of the batch, on its challenges**: `β`, the rounds `rs` and `λ`. -/
theorem layer_run (Tr : Trees F) (tagR tagC l : Nat) (P : Strat F) (x : BT F) (β lam : F) (rs : List F)
    (h : rs.length = Tr.n + l) :
    (Tr.layer tagR tagC l).run P x (β :: rs ++ [lam]) =
      (Tr.check l ((x, β), rs,
          scRunC (fun p => P (β :: p) tagR) 3 [] (Tr.target l x β) rs) (P (β :: rs) tagC)).bind
        (fun o => Tr.next l (o.1, lam, vlineAt o.2.1 o.2.2 lam) []) := by
  have e1 : List.take (1 + (Tr.n + l)) (β :: (rs ++ [lam])) = β :: rs := by
    rw [Nat.add_comm, List.take_succ_cons, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have e2 : List.drop (1 + (Tr.n + l)) (β :: (rs ++ [lam])) = [lam] := by
    rw [Nat.add_comm, List.drop_succ_cons, List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega)]; rfl
  simp only [Trees.layer, Red.comp, powRed, Red.step, scRedC, vlineRed]
  have e3 : List.take (1 + (Tr.n + l)) (β :: rs) = β :: rs := List.take_of_length_le (by simp; omega)
  simp [e1, e2, e3]
  cases Tr.check l ((x, β), rs, scRunC (fun p => P (β :: p) tagR) 3 [] (Tr.target l x β) rs) (P (β :: rs) tagC) <;> rfl

end Dsig.Verifier.IntMulCTreeRun
