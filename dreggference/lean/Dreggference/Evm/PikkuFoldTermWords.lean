-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldCoordRules

/-! Preserve the counter and live words across field calls. Accumulate into any of the three aligned terminal pairs. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 550000


def TerminalSlot (i : Nat) := i < 32 ∨ (48 ≤ i ∧ i < 138) ∨ 178 ≤ i ∧ i < 2300
instance (i : Nat) : Decidable (TerminalSlot i) := by unfold TerminalSlot;infer_instance

def AtK (F : Mem) (i : Nat) (a : Vec) := (reg F i,reg F (i+1)) = packK a
def Unaffected (F G : Mem) (i : Nat) :=
  ∀ j, TerminalSlot j → j ≠ i → j ≠ i+1 → reg G j = reg F j

variable {F G : Mem} {a b : Vec} {j k i : Nat}

theorem MulFrame.term (h : MulFrame F G) (hi : TerminalSlot i) : reg G i = reg F i := by
  rcases hi with q|q|q
  · exact h.low _ q
  · exact val_congr fun j l r => h j (.inr (.inl (by unfold scratchBase;omega)))
  · exact h.data _ (by unfold lam;omega)

theorem AddFrame.term (h : AddFrame F G) (hi : TerminalSlot i) : reg G i = reg F i :=
  h.low _ (by unfold TerminalSlot at hi;omega)

theorem AtK.move (p : AtK F i a) (l : reg G i = reg F i) (r : reg G (i+1) = reg F (i+1)) :
    AtK G i a := by rw [AtK,l,r];exact p

theorem AtK.lo (p : AtK F i a) : reg F i = half a 0 := congrArg Prod.fst p
theorem AtK.hi (p : AtK F i a) : reg F (i+1) = half a 4 := congrArg Prod.snd p
theorem AtK.ofHalves (l : reg F i = half a 0) (r : reg F (i+1) = half a 4) :
    AtK F i a := Prod.ext l r

theorem readWord {cd : Bytes} (hi : i < 2300) :
    Pushes cd F (getVar i) (reg F i) := readAt (32*i) (by omega)

theorem putWord (e : Env) {op : EvmStmt} {x : Nat} (hi : i < 2300)
    (h : Pushes e.ctx.calldata F op x) : Step e F (put F i x) (setVar i op) :=
  storeAt e (constPush (32*i) (by omega)) rfl h

theorem plusWord (e : Env) (hr : 2 < e.rank) (ha : Small a) (hb : Small b)
    (hi : i < 2300) (hj : 45 ≤ j ∧ j < 48) (hk : k+4 ≤ 8)
    (l : reg F i = half a k) (r : reg F j = half b k) :
    From e F (fun g => AddFrame F g ∧ reg g 43 = half (Reference.add a b) k)
      (plusRegs i j) := by
  refine call4_run e hr false ha hb hk _ _ ?_ ?_
  · rw [← l];exact readWord hi []
  · intro g h
    rw [← r,← h.low _ (.inr hj.1)]
    exact getAt j hj.2 []

theorem plusK (e : Env) (hr : 2 < e.rank) (ha : Small a) (hb : Small b)
    (hi : TerminalSlot i) (hj : TerminalSlot (i+1)) (p : AtK F i a) (q : AtK F 46 b) :
    From e F (fun g => Unaffected F g i ∧ AtK g i (Reference.add a b))
      (seqList (addCodePair i i)) := by
  have l : i+1 < 2300 := by unfold TerminalSlot at hj;omega
  have ne : 47 ≠ i := by unfold TerminalSlot at hi;omega
  unfold addCodePair fourOps
  refine hoare_cons (plusWord e hr ha hb (by omega) (by decide : 45 ≤ 46 ∧ 46 < 48)
    (by decide : 0+4 ≤ 8) p.lo q.lo) ?_
  apply C80.start
  rintro G ⟨g,u⟩
  let v := Reference.add a b
  let A := put G i (half v 0)
  have z : reg A 47 = half b 4 := (other _ _ ne).trans ((g.low _ (by decide)).trans q.hi)
  have t : reg A (i+1) = half a 4 :=
    (other _ _ (by omega)).trans ((g.term hj).trans p.hi)
  refine hoare_cons (putWord e (by omega : i < 2300) (regPush u (by decide))) ?_
  refine hoare_cons (plusWord e hr ha hb l (by decide : 45 ≤ 47 ∧ 47 < 48)
    (by decide : 4+4 ≤ 8) t z) ?_
  apply C80.start
  rintro H ⟨w,y⟩
  refine doneWith (putWord e l (regPush y (by decide))) ?_
  refine ⟨fun j hj n m => (other _ _ m).trans ((w.term hj).trans
    ((other _ _ n).trans (g.term hj))), AtK.ofHalves ?_ (same _ _ (pack_lt (add_small _ _) _))⟩
  exact (other _ _ (by omega)).trans ((w.term hi).trans (same _ _ (pack_lt (add_small _ _) _)))

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.MulFrame.term
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.plusK
