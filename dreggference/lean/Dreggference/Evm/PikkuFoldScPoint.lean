-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldScDifferences

/-! Read the stored evaluation point, subtract the field unit and evaluate both multiply-adds. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000


abbrev rBase : Nat := 0x3e40
def pointIdx (n : Nat) := pointSlot+2*n
def pointLoad (d : Nat) := eMload (eAdd (pushNat (rBase+32*d)) (eShl (getVar 22) (pushNat 6)))

variable {v : Slots} {F : Mem} {a b c r : Vec} {n i : Nat}

theorem point_visible (hn : n < 20) : GoodPair (pointIdx n) := by
  unfold GoodPair Visible pointIdx pointSlot lam memFsScratch
  omega

theorem point_read (e : Env) (p : View v F) (hn : n < 20) (q : v 22 = n)
    (d : Nat) (hd : d = 0 ∨ d = 1) :
    prun e.ctx.calldata (pointLoad d) (F,[]) = some (F,[v (pointIdx n+d)]) := by
  have eq : 32*(pointIdx n+d) = wadd (rBase+32*d) ((reg F 22 <<< 6)%2^256) := by
    rw [p _ (by decide),q,Nat.shiftLeft_eq]; unfold pointIdx pointSlot rBase wadd; omega
  have hi : Visible (pointIdx n+d) := by
    rcases hd with rfl | rfl
    · exact (point_visible hn).1
    · exact (point_visible hn).2
  rw [← p _ hi,reg,eq]
  rcases hd with rfl | rfl <;> rfl

theorem one_small : Small Reference.one :=
  small_tab _ (fun i _ => by split <;> decide)

theorem high_minus_one (h : Small r) : half (Reference.sub r Reference.one) 4 = half r 4 := by
  have q (j : Nat) (lo : 4 ≤ j) (hi : j < 8) : get (Reference.sub r Reference.one) j = get r j := by
    rw [Reference.sub,tab_get _ _ _ hi,Reference.one,tab_get _ _ _ hi,ite_eq_right (by omega),
      Nat.sub_zero,Nat.add_mod_left,Nat.mod_eq_of_lt (h _)]
  unfold half
  rw [q _ (by decide) (by decide),q _ (by decide) (by decide),
      q _ (by decide) (by decide),q _ (by decide) (by decide)]

def minusOne := fourOps true (pointLoad 0) (pushNat 1) 26 ++ [setVar 27 (pointLoad 1)]

theorem minus_one (e : Env) (hr : 2 < e.rank) (hn : n < 20) (idx : v 22 = n)
    (h : Small r) (p : ScPair v (pointIdx n) r) :
    Exec e (View v) (View (setPair v 26 (Reference.sub r Reference.one))) (seqList minusOne) := by
  apply C80.start
  intro f m
  have lo : v (pointIdx n) = half r 0 := congrArg Prod.fst p
  let u := setv v 26 (half (Reference.sub r Reference.one) 0)
  have hi : u (pointIdx n+1) = half r 4 :=
    (setv_ne _ _ (by unfold pointIdx pointSlot; omega)).trans (congrArg Prod.snd p)
  have iu : u 22 = n := (setv_ne _ _ (by decide)).trans idx
  refine chain (xs := fourOps true (pointLoad 0) (pushNat 1) 26)
    (y := setVar 27 (pointLoad 1)) (ys := [])
    (four_run e hr true m h one_small (by decide : 0+4 ≤ 8) (by decide : Visible 26) ?_ ?_) ?_
  · rw [← lo];exact point_read e m hn idx 0 (.inl rfl)
  · intro _ _
    rw [show half Reference.one 0 = 1 by decide +kernel]
    rfl
  apply C80.start
  intro g l
  change View u g at l
  have small : half (Reference.sub r Reference.one) 4 < 2^256 := pack_lt (sub_small _ _) 4
  refine doneWith (assign e g (by decide) _ ?_) (l.set 27 small)
  rw [high_minus_one h,← hi]; exact point_read e l hn iu 1 (.inr rfl)

def innerValue (c a b r : Vec) :=
  Reference.add (diff1 c a) (Reference.mul (Reference.sub r Reference.one) (halfDiff c a b))
def innerCode := productAdd (readSlot 26) (readSlot 27) 24 478 24
def finalCode := productAdd (pointLoad 0) (pointLoad 1) 24 474 17

theorem inner_run (e : Env) (hr : 5 < e.rank)
    (p : ScPair v 478 (diff1 c a)) (q : ScPair v 26 (Reference.sub r Reference.one))
    (h : ScPair v 24 (halfDiff c a b)) :
    Exec e (View v) (View (setPair v 24 (innerValue c a b r))) (seqList innerCode) := by
  apply C80.start
  intro f m
  exact product_add e hr (sub_small r Reference.one) (scale_small (diff2 c a b) pkfInv2)
    (sub_small (Reference.sub c a) a) (by decide : GoodPair 478) (by decide : GoodPair 24)
    (by decide : GoodPair 24) (by decide) m h p
    (slot_arg e m (by decide : Visible 26) (congrArg Prod.fst q))
    (slot_arg e m (by decide : Visible 27) (congrArg Prod.snd q))

theorem final_run (e : Env) (hr : 5 < e.rank) (hn : n < 20) (idx : v 22 = n)
    (ha : Small a) (h : Small r) (p : ScPair v 474 a) (q : ScPair v (pointIdx n) r)
    (u : ScPair v 24 (innerValue c a b r)) :
    Exec e (View v) (View (setPair v 17 (reduce2 c a b r))) (seqList finalCode) := by
  have low : v (pointIdx n) = half r 0 := congrArg Prod.fst q
  have high : v (pointIdx n+1) = half r 4 := congrArg Prod.snd q
  have hi : Small (innerValue c a b r) := add_small _ _
  apply C80.start
  intro f m
  refine product_add e hr h hi ha (by decide : GoodPair 474) (by decide : GoodPair 24)
    (by decide : GoodPair 17) (by decide) m u p ?_ ?_
  · intro g keep;rw [← low];exact point_read e (m.inputs keep) hn idx 0 (.inl rfl)
  · intro g keep;rw [← high];exact point_read e (m.inputs keep) hn idx 1 (.inr rfl)

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.minus_one
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.inner_run
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.final_run
