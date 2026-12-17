import Dsig.Verifier.IntMulCRun

/-! # The compiled batched tree reduction runs `batchTreeRed`

`Dsig.Verifier.IntMulC.layer` is layer `l` of a batched tree GKR over the token: `β` and its
powers, the batched claim, the cubic rounds, the children, the check `c' = eq(p, y*) Σ β^t a_t b_t`,
the line challenge `λ`, and the next state. `Dsig.Spine.IntMulSound.Trees.layer` is the same layer
as a composition of reductions.

* `layer_run`: on the challenges `β :: rs ++ [λ]` the reduction `Trees.layer` runs the children's
  check on the rounds' last claim and then the next state (`Trees.check`, `Trees.next`).
* `sumW_ofNat`, `active_eq`, `rank_eq`: the compiled word sums, the active test and a tree's rank
  among the active ones are the numbers `Trees.rank` counts, given the depths (`rankN`).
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

/-! ## The compiled layer's counts -/

section Counts

variable {env : Env F}

theorem sumW_ofNat (k : Nat) (f : UInt64 → UInt64) (hk : k < 2 ^ 64) :
    IntMulC.sumW (UInt64.ofNat k) f = UInt64.ofNat (((List.range k).map fun i => (f (UInt64.ofNat i)).toNat).sum) := by
  unfold IntMulC.sumW
  rw [loop_eq, u_ofNat hk]
  clear hk
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, ih, List.map_append, List.sum_append]
    simp [UInt64.ofNat_add, UInt64.ofNat_toNat]

/-- The trees of a batch active at layer `l` among the first `k`. -/
def rankN (dep : Nat → Nat) (l k : Nat) : Nat := ((List.range k).filter fun k' => decide (l < dep k')).length

theorem active_eq (second : Bool) (dep : Nat → Nat) (l k : Nat) (hl : l < 2 ^ 64)
    (hd : (IntMulC.depthOf (Model env) second (UInt64.ofNat k)).toNat = dep k) :
    IntMulC.active (H := Model env) second (UInt64.ofNat l) (UInt64.ofNat k) = decide (l < dep k) := by
  unfold IntMulC.active
  rw [← hd, decide_eq_decide.mpr (UInt64.ofNat_lt_iff hl)]

theorem rankN_succ (dep : Nat → Nat) (l k : Nat) :
    rankN dep l (k + 1) = rankN dep l k + (if l < dep k then 1 else 0) := by
  unfold rankN
  rw [List.range_succ, List.filter_append, List.length_append]
  by_cases h : l < dep k <;> simp [h]

theorem rank_eq (second : Bool) (dep : Nat → Nat) (l k : Nat) (hl : l < 2 ^ 64) (hk : k < 2 ^ 64)
    (hd : ∀ k', k' < k → (IntMulC.depthOf (Model env) second (UInt64.ofNat k')).toNat = dep k') :
    IntMulC.rank (H := Model env) second (UInt64.ofNat l) (UInt64.ofNat k) = UInt64.ofNat (rankN dep l k) := by
  unfold IntMulC.rank
  rw [sumW_ofNat k _ hk]
  congr 1
  clear hk
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih (fun k' hk' => hd k' (by omega)), rankN_succ]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    rw [show (UInt64.ofNat k) = UInt64.ofNat k from rfl, active_eq second dep l k hl (hd k (by omega))]
    by_cases h : l < dep k <;> simp [h]

end Counts

end Dsig.Verifier.IntMulCTreeRun
