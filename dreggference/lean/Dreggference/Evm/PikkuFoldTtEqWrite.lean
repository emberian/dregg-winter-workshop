-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldTtEqLoad

/-! Write the high child and subtract it from the saved low child, preserving every other equality weight. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 550000


def offsetStore (p k : Nat) (x : EvmStmt) :=
  mstore (eAdd (pushNat (32*p)) (getVar k)) x
def upperOps := [offsetStore eqSlot 137 (getVar 46),offsetStore (eqSlot+1) 137 (getVar 47)]
def lowerHalf (l : Nat) :=
  [call4 true (getVar (478+l)) (getVar (46+l)),offsetStore (eqSlot+l) 136 (getVar 43)]
def eqWriteOps := upperOps ++ (lowerHalf 0 ++ lowerHalf 1)

def ChildKeep (F : Mem) (i j : Nat) (G : Mem) :=
  ∀ k, TerminalSlot k → k ≠ i → k ≠ j → reg G k = reg F k

variable {F G : Mem} {a b : Vec} {p k j n l : Nat}

theorem offset_write (e : Env) {op : EvmStmt} {x : Nat} (hp : p ≤ 2000)
    (hk : k < 2300) (hj : j < 32) (q : reg F k = j*64) (v : Pushes e.ctx.calldata F op x) :
    Step e F (put F (p+2*j) x) (offsetStore p k op) := by
  have t : Pushes e.ctx.calldata F (getVar k) (j*64) := by rw [← q];exact readWord hk
  exact storeAt e (plusPush (constPush _ (by omega)) t (by omega)) (by omega) v

def upperMem (F : Mem) (j : Nat) (v : Vec) :=
  put (put F (eqSlot+2*j) (half v 0)) (eqSlot+2*j+1) (half v 4)

theorem eq_upper_run (e : Env) (hj : j < 32)
    (q : reg F 137 = j*64) (v : AtK F 46 a) : Step e F (upperMem F j a) (seqList upperOps) := by
  let A := put F (eqSlot+2*j) (half a 0)
  have l : reg A 137 = j*64 := (other _ _ (by unfold eqSlot;omega)).trans q
  have t : reg A 47 = half a 4 := (other _ _ (by unfold eqSlot;omega)).trans v.hi
  unfold upperMem
  rw [show eqSlot+2*j+1 = eqSlot+1+2*j by omega]
  exact hoare_seq (offset_write e (p := eqSlot) (by decide) (by decide) hj q
    (regPush v.lo (by decide))) (offset_write e (p := eqSlot+1) (by decide) (by decide) hj l
      (regPush t (by decide)))

theorem eq_lower_run (e : Env) (hr : 2 < e.rank) (ha : Small a) (hb : Small b)
    (hj : j < 16) (hl : l < 2) (q : reg F 136 = j*64)
    (u : reg F (478+l) = half a (4*l)) (v : reg F (46+l) = half b (4*l)) :
    From e F (fun g => ChildKeep F (eqSlot+2*j+l) (eqSlot+2*j+l) g ∧
        reg g (eqSlot+2*j+l) = half (Reference.sub a b) (4*l) ∧ reg g 47 = reg F 47)
      (seqList (lowerHalf l)) := by
  unfold lowerHalf
  refine hoare_cons (call4_run e hr true ha hb (by omega : 4*l+4 ≤ 8) _ _ ?_ ?_) ?_
  · rw [← u]; exact readWord (by omega) []
  · intro g h
    rw [← v,← h.low (46+l) (by omega)]
    exact getAt _ (by omega) []
  apply C80.start
  rintro G ⟨keep,res⟩
  have off := (keep.low 136 (by decide)).trans q
  refine doneWith (offset_write e (p := eqSlot+l) (by unfold eqSlot;omega)
    (by decide) (by omega) off (regPush res (by decide))) ?_
  rw [show eqSlot+l+2*j = eqSlot+2*j+l by omega]
  exact ⟨fun i hi ne _ => (other _ _ ne).trans (keep.term hi),
    same _ _ (pack_lt (sub_small a b) (4*l)),
    (other _ _ (by unfold eqSlot;omega)).trans (keep.low _ (by decide))⟩

theorem lower_pair (e : Env) (hr : 2 < e.rank) (ha : Small a) (hb : Small b)
    (hj : j < 16) (q : reg F 136 = j*64) (old : AtK F 478 a) (v : AtK F 46 b) :
    From e F (fun g => ChildKeep F (eqSlot+2*j) (eqSlot+2*j+1) g ∧
        AtK g (eqSlot+2*j) (Reference.sub a b)) (seqList (lowerHalf 0 ++ lowerHalf 1)) := by
  have runL := eq_lower_run e hr ha hb hj (by decide : 0 < 2) q old.lo v.lo
  simp only [Nat.add_zero,Nat.mul_zero] at runL
  refine chain (xs := lowerHalf 0) (y := call4 true (getVar 479) (getVar 47))
    (ys := (lowerHalf 1).tail)
    runL ?_
  apply C80.start
  rintro G ⟨g,t,r⟩
  have keep (i : Nat) (hi : TerminalSlot i) (l : i < 500) : reg G i = reg F i :=
    g i hi (by unfold eqSlot;omega) (by unfold eqSlot;omega)
  have q' := (keep 136 (by decide) (by decide)).trans q
  have u := (keep 479 (by decide) (by decide)).trans old.hi
  have runH := eq_lower_run e hr ha hb hj (by decide : 1 < 2) q' u (r.trans v.hi)
  simp only [Nat.mul_one] at runH
  refine hoare_weaken (fun _ h => h) (imply ?_) (fun _ h => h) runH
  rintro H ⟨k,w,_⟩
  exact ⟨fun i hi l h => (k i hi h h).trans (g i hi l l),
    AtK.ofHalves (a := Reference.sub a b) ((k (eqSlot+2*j) (.inr (.inr (by unfold eqSlot;omega))) (by omega) (by omega)).trans t) w⟩

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.eq_upper_run
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.lower_pair
