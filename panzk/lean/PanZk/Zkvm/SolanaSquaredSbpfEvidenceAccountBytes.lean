-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceAccountCount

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

variable {H : Comp} {Q : Asked} {Program Curve : RegionPost}

/-- Old bytes outside the account start at zero. On the after pass this
covers every whole extension cell, including a partial new last cell.
On the before pass it covers the unused high bits of a partial last word. -/
def OldBytes (mem : Heap) (c : Word) (after : Bool) (left old one : Word) : Prop :=
  ∀ j : Nat, 8*j+9 ≤ left.toNat →
    (old.toNat < 8*j+9 → after = true → (mem (c + w64 j)).1 = 0#64) ∧
    (left.toNat < 8*j+16 → after = false →
      (mem (c + w64 j)).1 &&& ~~~(one - 1#64) = 0#64)

private theorem oldBytes_part {c left old one : Word} {after : Bool} {n : Nat}
    (size : n ≤ 17)
    (ok : ∀ q ∈ List.range n, columnSafe mem after c left old one q)
    (tail : 8*n < left.toNat →
      OldBytes mem (c + w64 n) after (left - w64 (8*n)) (dataOld old (w64 (8*n))) one) :
    OldBytes mem c after left old one := by
  intro j active
  by_cases inBlock : j < n
  · have h := ok j (List.mem_range.mpr inBlock)
    have ha : (w64 (8*j+9)).toNat = 8*j+9 := by
      rw [w64,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    have hb : (w64 (8*j+16)).toNat = 8*j+16 := by
      rw [w64,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    unfold columnSafe inColumn at h
    rw [ha,hb,decide_eq_true active] at h
    exact ⟨fun hlt => h.1 rfl (decide_eq_false (by omega)), h.2 rfl⟩
  · have lo : 8*n < left.toNat := by omega
    have e : (w64 (8*n)).toNat = 8*n := by
      rw [w64,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    have sub : (left - w64 (8*n)).toNat = left.toNat - 8*n := by
      rw [BitVec.toNat_sub,e]; have := left.isLt; omega
    have prev : (dataOld old (w64 (8*n))).toNat = old.toNat - 8*n := by
      unfold dataOld
      rw [e]
      split
      · rw [BitVec.toNat_sub,e]; have := old.isLt; omega
      · rw [show (0#64).toNat = 0 by rfl]; omega
    have t := tail lo (j-n) (by rw [sub]; omega)
    rw [prev,sub,BitVec.add_assoc,← MlDsaBook.w64_add,Nat.add_sub_of_le (by omega : n ≤ j)] at t
    exact ⟨fun hlt => t.1 (by omega),fun hlt => t.2 (by omega)⟩

theorem DataBlockOk.oldBytes {c left cs ret} (run : DataBlockOk mem c left cs ret) :
    OldBytes mem c ((cs.getD 29 0#64).getLsbD 0) left (cs.getD 28 0#64) (cs.getD 26 0#64) := by
  induction run with
  | @finish c left cs st spill count ret step out =>
    refine oldBytes_part (by decide : 17 ≤ 17) step.safe ?_
    have h := step.lastEq.symm
    rw [decide_eq_true_eq] at h
    intro lo j active
    have := left.isLt
    rw [BitVec.toNat_sub, w64, BitVec.toNat_ofNat] at active
    split at h <;> omega
  | @more c left cs st spill count ret step next ih =>
    refine oldBytes_part (by decide : 17 ≤ 17) step.safe fun _ => ?_
    have len := step.length
    rw [MlDsaBook.getD_append_r (by omega), MlDsaBook.getD_append_r (by omega),
      MlDsaBook.getD_append_r (by omega),len] at ih
    change OldBytes mem _ (((cs.getD 29 0#64) &&& 3#64).getLsbD 0) _ _ _ at ih
    rw [BitVec.getLsbD_and,show (3#64).getLsbD 0 = true by rfl,Bool.and_true] at ih
    exact ih

/-- The six initial cells are checked in either branch of the head call.
Only the remaining bytes can require a continuation. -/
theorem DataHeadOk.checkedColumn {c bits cs ret} (run : DataHeadOk mem c bits cs ret)
    (q : Nat) (hq : q ∈ List.range 6) :
    columnSafe mem (bits.getLsbD 0) (c + 11#64) (dataField mem c bits 10 + 8#64)
      ((mem (c + 10#64)).1 + 8#64) (byteShlSpec 1#64 (dataField mem c bits 10)) q := by
  cases run with
  | finish step _ | more step _ => exact step.safe q hq

theorem DataHeadOk.oldBytes {c bits cs ret} (run : DataHeadOk mem c bits cs ret) :
    OldBytes mem (c + 11#64) (bits.getLsbD 0) (dataField mem c bits 10 + 8#64)
      ((mem (c + 10#64)).1 + 8#64) (byteShlSpec 1#64 (dataField mem c bits 10)) := by
  refine oldBytes_part (by decide : 6 ≤ 17) run.checkedColumn ?_
  cases run with
  | @finish _ _ _ st spill count _ step out =>
    have h := step.lastEq.symm
    rw [decide_eq_true_eq] at h
    intro lo j active
    rw [BitVec.toNat_sub,w64,BitVec.toNat_ofNat] at active
    split at h <;> omega
  | @more _ _ _ st spill count _ step next =>
    intro _
    have len := step.length
    have ih := next.oldBytes
    rw [MlDsaBook.getD_append_r (by omega), MlDsaBook.getD_append_r (by omega),
      MlDsaBook.getD_append_r (by omega),len] at ih
    have hflags : (headFlags bits).getLsbD 0 = bits.getLsbD 0 := by
      unfold headFlags
      rw [BitVec.getLsbD_xor,BitVec.getLsbD_and,BitVec.getLsbD_and,
        show (3#64).getLsbD 0 = true by rfl,show (4#64).getLsbD 0 = false by rfl]
      simp
    rw [BitVec.add_assoc,← hflags]
    exact ih

#assert_std_axioms DataBlockOk.oldBytes DataHeadOk.checkedColumn DataHeadOk.oldBytes

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
