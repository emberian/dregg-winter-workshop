-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldTraceWeights

/-! Execute the two trace weight loops, keeping their common rejection cursor and proving the physical row addresses. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000


def count (row : Bool) := if row then 32 else 17
def startCol (row : Bool) := if row then 17 else 0
def weightExpr (row : Bool) :=
  let first := if row then eShl (getVar 22) (pushNat 5) else eMul (getVar 22) (pushNat 17)
  eAdd (pushNat (if row then mu else lam)) (eShl (eAdd first (getVar 23)) (pushNat 5))
def weightStore (row : Bool) := mstore (weightExpr row) (getVar 47)
def weightLoop (row : Bool) := whileDo (eLt (getVar 23) (pushNat (count row))) (seqList [
  .callFn 8,weightStore row,setVar 23 (eAdd (getVar 23) (pushNat 1))])

def RowInv (row : Bool) (base : Mem) (s : FsTranscript) (t : Nat) (F : Mem) :=
  Preserve base F ∧ reg F 23 ≤ count row ∧ Filled s (49*t+startCol row+reg F 23) F

variable {s : FsTranscript} {t : Nat} {base F : Mem}

theorem weight_write (e : Env) (row : Bool) (ht : t < 6) (h22 : reg F 22 = t)
    (h23 : reg F 23 < count row) :
    Step e F (store F (wt (49*t+startCol row+reg F 23)) (reg F 47)) (weightStore row) := by
  apply exactStep
  cases row with
  | false =>
    change reg F 23 < 17 at h23
    have eq : wt (49*t+startCol false+reg F 23) =
        wadd lam ((wadd (wmul (reg F 22) 17) (reg F 23) <<< 5)%2^256) := by
      rw [show startCol false = 0 by rfl,Nat.add_zero,wt_lam _ _ h23,h22]
      simp only [lam,wadd,wmul,Nat.shiftLeft_eq]
      omega
    rw [eq]; rfl
  | true =>
    change reg F 23 < 32 at h23
    have eq : wt (49*t+startCol true+reg F 23) =
        wadd mu ((wadd ((reg F 22 <<< 5)%2^256) (reg F 23) <<< 5)%2^256) := by
      rw [show startCol true = 17 by rfl,wt_mu _ _ h23,h22]
      simp only [mu,wadd,Nat.shiftLeft_eq]
      omega
    rw [eq]; rfl

theorem row_run (e : Env) (hr : 8 < e.rank) (row : Bool) (s : FsTranscript)
    (base : Mem) (ht : t < 6) (index : reg base 22 = t) :
    Exec e (RowInv row base s t) (fun f => Preserve base f ∧
      Filled s (49*t+startCol row+count row) f) (weightLoop row) := by
  have bounds : startCol row + count row ≤ 49 := by cases row <;> decide
  refine loop (fun f => wlt (reg f 23) (count row)) ?_ ?_ ?_
  · intro f _
    cases row <;> rfl
  · apply C80.start
    intro f ⟨⟨keep,_,a,j,b⟩,c⟩
    rw [wlt_eq,ite01_ne_zero] at c
    have lt : 49*t+startCol row+reg f 23 < 6*49 := by omega
    refine hoare_cons (fq_call e hr b.cursor) ?_
    apply C80.start
    intro g hit
    have h := keep.trans (Preserve.fq hit.1)
    have g22 := (h.1 22 (by decide)).trans index
    have eq := hit.1.low 23 (by decide)
    let n := 49*t+startCol row+reg g 23
    have hl : n < 6*49 := by unfold n; omega
    let A := store g (wt n) (reg g 47)
    have save : Filled s (n+1) A := by
      unfold A n; rw [eq]; exact advance_weight b lt hit
    have x : reg A 23 = reg f 23 := by
      have lo := (wt_bounds hl).1
      unfold lam at lo
      exact (reg_store _ _ (by omega)).trans eq
    have hold : Preserve base A := h.wt _ hl
    refine hoare_cons (weight_write e row ht g22 (by omega)) ?_
    refine doneWith (assign e A (by decide) (reg f 23+1) ?_) ?_
    · have d : reg f 23+1 = wadd (reg A 23) 1 := by rw [x,wadd_small (by omega)]
      rw [d]; rfl
    · have d : reg (put A 23 (reg f 23+1)) 23 = reg f 23+1 := same _ _ (by omega)
      refine ⟨hold.tmp _ (by decide),by rw [d];exact c,?_⟩
      rw [d,show 49*t+startCol row+(reg f 23+1) = n+1 by unfold n;omega]
      exact save.tmp _ (by decide) hl
  · intro f h c
    rw [wlt_eq,ite01_eq_zero] at c
    exact ⟨h.1,by rw [show count row = reg f 23 from Nat.le_antisymm (Nat.le_of_not_lt c) h.2.1]
                  exact h.2.2⟩

def weightsCode := [setVar 23 (pushNat 0),weightLoop false,setVar 23 (pushNat 0),weightLoop true]

theorem weights_run (e : Env) (hr : 8 < e.rank) (ht : t < 6) (index : reg F 22 = t)
    (p : Filled s (49*t) F) :
    From e F (fun g => Preserve F g ∧ Filled s (49*(t+1)) g) (seqList weightsCode) := by
  let A := put F 23 0
  have a : RowInv false F s t A := by
    refine ⟨(Preserve.refl _).tmp _ (by decide),?_,?_⟩ <;> rw [show reg A 23 = 0 from same _ _ (by decide)]
    · decide
    · exact p.tmp _ (by decide) (by omega)
  unfold weightsCode
  refine hoare_cons (assign e F (by decide) 0 rfl) ?_
  refine hoare_cons (enter a (row_run e hr false s F ht index)) ?_
  apply C80.start
  intro g ⟨keep,u⟩
  let B := put g 23 0
  have b : RowInv true F s t B := by
    refine ⟨keep.tmp _ (by decide),?_,?_⟩ <;> rw [show reg B 23 = 0 from same _ _ (by decide)]
    · decide
    · exact u.tmp _ (by decide) (by change 49*t+0+17 ≤ 6*49; omega)
  refine hoare_cons (assign e g (by decide) 0 rfl) ?_
  refine hoare_weaken (fun _ h => h) (imply ?_) (fun _ h => h) (enter b (row_run e hr true s F ht index))
  intro f q
  exact ⟨q.1,by rw [show 49*(t+1) = 49*t+17+32 by omega]; exact q.2⟩

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.weights_run
