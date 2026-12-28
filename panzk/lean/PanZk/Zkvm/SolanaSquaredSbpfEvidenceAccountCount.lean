-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.MlDsaBook.Sponge
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceAccountHead

/-! Count cells independently of the sponge. An extra block that only takes
spill and padding contributes no changes. The counter word encodes the
ordinary natural count, including the last partially used cell. -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.ProofFission.Book (Below)
open PanZk.Zkvm.MlDsaBook (vs)

set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
  {V : Nat → Word} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}

theorem differentCells_le (mem : Heap) (c : Word) (n : Nat) : differentCells mem c n ≤ n :=
  Nat.le_trans (List.length_filter_le _ _) (by simp)

theorem differentCells_succ (mem : Heap) (c : Word) (n : Nat) :
    differentCells mem c (n+1) = differentCells mem c n + (cellDiff mem c n).toNat := by
  unfold differentCells
  rw [List.range_succ, List.filter_append, List.length_append, List.filter_cons]
  cases cellDiff mem c n <;> rfl

theorem differentCells_add (mem : Heap) (c : Word) (n m : Nat) :
    differentCells mem c (n+m) = differentCells mem c n + differentCells mem (c + w64 n) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [← Nat.add_assoc, differentCells_succ, ih, differentCells_succ _ _ m,
      Nat.add_assoc]
    simp only [cellDiff, MlDsaBook.w64_add, BitVec.add_assoc]

def dataCells (left : Word) := (left.toNat - 1) / 8

theorem changedIn_eq (mem : Heap) (c left : Word) (n : Nat) (bound : n ≤ 17) :
    changedIn mem c left (List.range n) = differentCells mem c (min n (dataCells left)) := by
  induction n with
  | zero => simp [changedIn, differentCells]
  | succ n ih =>
    have test : inColumn left n = decide (n < dataCells left) := by
      unfold inColumn dataCells w64
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact decide_eq_decide.mpr (by omega)
    unfold changedIn at *
    rw [List.range_succ, List.filter_append, List.length_append, ih (by omega),
      List.filter_cons]
    simp only [test]
    by_cases h : n < dataCells left
    · rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega), differentCells_succ,
        decide_eq_true h, Bool.and_true]
      cases cellDiff mem c n <;> rfl
    · rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega), decide_eq_false h,
        Bool.and_false]
      simp

private theorem leftSub (left : Word) (n : Nat) (h : n ≤ left.toNat) :
    (left - w64 n).toNat = left.toNat - n := by
  have := left.isLt
  rw [BitVec.toNat_sub, w64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2^64)]
  omega

private theorem countNext (mem : Heap) (c left : Word) (n : Nat)
    (hn : n ≤ 17) (h : 8*n < left.toNat) :
    changedIn mem c left (List.range n) +
      differentCells mem (c + w64 n) (dataCells (left - w64 (8*n))) =
      differentCells mem c (dataCells left) := by
  rw [changedIn_eq _ _ _ _ hn, Nat.min_eq_left (by unfold dataCells; omega),
    ← differentCells_add]
  unfold dataCells
  rw [leftSub left _ (by omega), show n + (left.toNat - 8*n - 1) / 8 = (left.toNat-1)/8 by omega]

theorem DataBlockOk.count {c left cs ret} (ok : DataBlockOk mem c left cs ret) :
    (mem ret).2 = cs.getD 27 0#64 + w64 (differentCells mem c (dataCells left)) := by
  induction ok with
  | @finish c left cs st spill count ret step out =>
    have h := step.lastEq.symm
    rw [decide_eq_true_eq] at h
    rw [out.2, step.countEq, changedIn_eq _ _ _ _ (by decide), Nat.min_eq_right (by
      unfold dataCells; split at h <;> omega)]
  | @more c left cs st spill count ret step next ih =>
    have h := step.lastEq.symm
    rw [decide_eq_false_iff_not] at h
    have hlen := step.length
    rw [ih, MlDsaBook.getD_append_r (by omega), hlen]
    change count + w64 (differentCells mem (c + w64 17) (dataCells (left - w64 (8*17)))) = _
    rw [step.countEq, BitVec.add_assoc, ← MlDsaBook.w64_add, countNext _ _ _ _ (by decide)
      (by split at h <;> omega)]

theorem DataHeadOk.count {c bits cs ret} (ok : DataHeadOk mem c bits cs ret)
    (bound : (dataField mem c bits 10).toNat + 8 < 2^64) :
    (mem ret).2 =
      w64 (differentCells mem (c + 11#64) (((dataField mem c bits 10).toNat + 7) / 8)) := by
  have size : ((dataField mem c bits 10).toNat + 7) / 8 =
      dataCells (dataField mem c bits 10 + 8#64) := by
    unfold dataCells
    rw [BitVec.toNat_add, show (8#64).toNat = 8 by rfl,Nat.mod_eq_of_lt bound]; omega
  rw [size]
  cases ok with
  | @finish _ _ _ st spill count _ step out =>
    have h := step.lastEq.symm
    rw [decide_eq_true_eq] at h
    rw [out.2, step.countEq, changedIn_eq _ _ _ _ (by decide), Nat.min_eq_right (by
      unfold dataCells; split at h <;> omega)]
  | @more _ _ _ st spill count _ step next =>
    have h := step.lastEq.symm
    rw [decide_eq_false_iff_not] at h
    have hlen := step.length
    rw [next.count, MlDsaBook.getD_append_r (by omega), hlen,
      show c + 17#64 = c + 11#64 + w64 6 by rw [BitVec.add_assoc]; rfl]
    change count + w64 (differentCells mem _ (dataCells (_ - w64 (8*6)))) = _
    rw [step.countEq, ← MlDsaBook.w64_add, countNext _ _ _ _ (by decide)
      (by split at h <;> omega)]

#assert_std_axioms DataBlockOk.count DataHeadOk.count differentCells_add

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
