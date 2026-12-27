-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldTableScales

/-! Eight 16-entry unpack loops construct the quarter wave, starting after the special 65536 entry. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 550000


def Lower (F G : Mem) := ∀ j, j < 28 ∨ 48 ≤ j ∧ j < quarterBase → reg G j = reg F j
def QuarterOK (n : Nat) (F : Mem) :=
  ∀ i, i ≤ 16*n → reg F (quarterBase+i) = get quarter i
def LoadedRows (base : Mem) (n : Nat) (F : Mem) := InitOK base F ∧ QuarterOK n F

variable {base F G : Mem} {n : Nat}

theorem InitOK.move (p : InitOK base F) (q : Lower F G) : InitOK base G := by
  refine ⟨p.toBeforeScale.move (fun i hi => q i ?_),?_⟩
  · unfold scaleBase at hi;unfold quarterBase;omega
  · intro m hm i hi
    rw [q _ (by unfold scaleBase quarterBase;omega),q _ (by unfold scaleBase quarterBase;omega)]
    exact p.scale m hm i hi

theorem load_quarter (e : Env) (hn : n < 8) :
    Exec e (LoadedRows base n) (LoadedRows base (n+1)) (initOp (11+n)) := by
  apply C80.start
  intro f ⟨p,q⟩
  refine hoare_weaken (fun _ h => h) (imply ?_) (fun _ h => h)
    (checked e _ _ _ (quarter_cert n hn) f (no_input f))
  intro g ⟨k,rows'⟩
  have keep (j : Nat) (h : j < 28 ∨ 48 ≤ j ∧ j ≤ quarterBase+16*n) :
      reg g j = reg f j := by
    apply k
    simp only [quarterZone,zone,decide_eq_false_iff_not]; unfold quarterBase at *; omega
  refine ⟨p.move fun i hi => keep i (by omega),?_⟩
  intro i hi
  by_cases l : i ≤ 16*n
  · rw [keep _ (by unfold quarterBase; omega),q _ l]
  · have rowEq := has_row.mp rows' (i-(1+16*n)) (by omega)
    rwa [show quarterBase+1+16*n+(i-(1+16*n)) = quarterBase+i by omega,
      show 1+16*n+(i-(1+16*n)) = i by omega] at rowEq

def unpackEight := ops (initAt 11) 8

theorem unpack_quarter (e : Env) :
    Exec e (LoadedRows base 0) (LoadedRows base 8) (seqList unpackEight) := by
  change Exec e _ _ (seqList [initOp 11,initOp 12,initOp 13,initOp 14,initOp 15,
    initOp 16,initOp 17,initOp 18])
  refine hoare_cons (load_quarter e (by decide : 0 < 8)) ?_
  refine hoare_cons (load_quarter e (by decide : 1 < 8)) ?_
  refine hoare_cons (load_quarter e (by decide : 2 < 8)) ?_
  refine hoare_cons (load_quarter e (by decide : 3 < 8)) ?_
  refine hoare_cons (load_quarter e (by decide : 4 < 8)) ?_
  refine hoare_cons (load_quarter e (by decide : 5 < 8)) ?_
  refine hoare_cons (load_quarter e (by decide : 6 < 8)) ?_
  exact load_quarter e (by decide : 7 < 8)

theorem InitOK.first_row (p : InitOK base F) :
    LoadedRows base 0 (put F quarterBase 65536) := by
  let g := put F quarterBase 65536
  have h : Lower F g := fun _ hi => other _ _ (by unfold quarterBase at *;omega)
  refine ⟨p.move h,?_⟩
  intro i hi
  have eq : i = 0 := by omega
  subst i
  exact (same _ _ (by decide : 65536 < 2^256)).trans (by decide)

theorem init_quarter (e : Env) :
    Exec e (InitOK base) (LoadedRows base 0) (initOp 10) := by
  apply C80.start
  intro f p
  exact doneWith (exactStep (G := put f quarterBase 65536) rfl) (p.first_row)

def initHead := prepTables ++ (initOp 9 :: initOp 10 :: unpackEight)
theorem initial_tables (e : Env) (F : Mem) : From e F (LoadedRows F 8) (seqList initHead) := by
  refine chain (xs := prepTables) (y := initOp 9) (ys := initOp 10 :: unpackEight) (table_prep e F) ?_
  exact hoare_cons (scale_loop e) (hoare_cons (init_quarter e) (unpack_quarter e))

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.initial_tables
