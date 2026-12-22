-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldScSlots

/-! Composition rules for the paired instructions of the degree-two recurrence. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000


variable {F : Mem} {v : Slots} {i j k n x : Nat} {a b : Vec}

def fourOps (minus : Bool) (a b : EvmStmt) (j : Nat) :=
  [call4 minus a b,writeSlot j (getVar 43)]

theorem four_run (e : Env) (hr : 2 < e.rank) (minus : Bool) (pv : View v F)
    (ha : Small a) (hb : Small b) (hn : n+4 ≤ 8)
    {left right : EvmStmt} (hk : Visible k)
    (hl : prun e.ctx.calldata left (F,[]) = some (F,[half a n]))
    (hh : ∀ G, AddFrame F G → prun e.ctx.calldata right (G,[]) = some (G,[half b n])) :
    From e F (View (setv v k (half (op4 minus a b) n))) (seqList (fourOps minus left right k)) := by
  have small : Small (op4 minus a b) := by
    cases minus
    · exact add_small _ _
    · exact sub_small _ _
  refine hoare_seq (call4_run e hr minus ha hb hn left right hl hh) ?_
  apply C80.start
  intro g ⟨keep,z⟩
  refine doneWith (slot_write e g k (half (op4 minus a b) n) hk ?_)
    ((pv.add keep).set k (pack_lt small n))
  rw [← z]; rfl

def subCode (i j k : Nat) :=
  fourOps true (readSlot i) (readSlot j) k ++
    fourOps true (readSlot (i+1)) (readSlot (j+1)) (k+1)

theorem sub_pair (e : Env) (hr : 2 < e.rank) (ha : Small a) (hb : Small b)
    (hi : GoodPair i) (hj : GoodPair j) (hk : GoodPair k)
    (ni : i+1 ≠ k) (nj : j+1 ≠ k) (p : ScPair v i a) (q : ScPair v j b) :
    Exec e (View v) (View (setPair v k (Reference.sub a b))) (seqList (subCode i j k)) := by
  let m := setv v k (half (Reference.sub a b) 0)
  have l1 : v i = half a 0 := congrArg Prod.fst p
  have l2 : v j = half b 0 := congrArg Prod.fst q
  have h1 : m (i+1) = half a 4 := (setv_ne _ _ ni).trans (congrArg Prod.snd p)
  have h2 : m (j+1) = half b 4 := (setv_ne _ _ nj).trans (congrArg Prod.snd q)
  apply C80.start
  intro f h
  refine chain (xs := fourOps true (readSlot i) (readSlot j) k)
    (y := call4 true (readSlot (i+1)) (readSlot (j+1))) (ys := [writeSlot (k+1) (getVar 43)])
    (four_run e hr true h ha hb (by decide : 0+4 ≤ 8) hk.1 ?_ ?_) ?_
  · rw [← l1]; exact slot_read h _ hi.1 []
  · intro g hg; rw [← l2]; exact slot_read (h.add hg) _ hj.1 []
  apply C80.start
  intro g hg
  change View m g at hg
  refine four_run e hr true hg ha hb (by decide : 4+4 ≤ 8) hk.2 ?_ ?_
  · rw [← h1]; exact slot_read hg _ hi.2 []
  · intro u hu; rw [← h2]; exact slot_read (hg.add hu) _ hj.2 []

def addCodePair (i k : Nat) :=
  fourOps false (readSlot i) (getVar 46) k ++ fourOps false (readSlot (i+1)) (getVar 47) (k+1)

theorem add_pair (e : Env) (hr : 2 < e.rank) (ha : Small a) (hb : Small b)
    (hi : GoodPair i) (hk : GoodPair k) (ni : i+1 ≠ k)
    (vF : View v F) (p : ScPair v i a) (q : (reg F 46,reg F 47) = packK b) :
    From e F (View (setPair v k (Reference.add a b))) (seqList (addCodePair i k)) := by
  have l : v i = half a 0 := congrArg Prod.fst p
  have u : reg F 46 = half b 0 := congrArg Prod.fst q
  have z : reg F 47 = half b 4 := congrArg Prod.snd q
  let m := setv v k (half (Reference.add a b) 0)
  have h1 : m (i+1) = half a 4 := (setv_ne _ _ ni).trans (congrArg Prod.snd p)
  unfold addCodePair fourOps
  refine hoare_seq (call4_run e hr false ha hb (by decide : 0+4 ≤ 8) _ _ ?_ ?_) ?_
  · rw [← l];exact slot_read vF _ hi.1 []
  · intro g fg
    rw [← u,← fg.low _ (by decide)];rfl
  apply C80.start
  intro g ⟨fg,res⟩
  let A := put g k (half (Reference.add a b) 0)
  have hm : View m A := (vF.add fg).set k (pack_lt (add_small a b) 0)
  have ne : 47 ≠ k := by have := hk.1; unfold Visible lam at this;omega
  have hz : reg A 47 = half b 4 := (other _ _ ne).trans ((fg.low _ (by decide)).trans z)
  refine hoare_seq (slot_write e g k (half (op4 false a b) 0) hk.1 (by rw [← res];rfl)) ?_
  refine four_run e hr false hm ha hb (by decide : 4+4 ≤ 8) hk.2 ?_ ?_
  · rw [← h1]; exact slot_read hm _ hi.2 []
  · intro t h;rw [← hz,← h.low _ (by decide)];rfl

theorem slot_arg (e : Env) (h : View v F) (hi : Visible i) (eq : v i = x) :
    CallArg e F (readSlot i) x := fun _ p => by rw [← eq]; exact slot_read (h.inputs p) _ hi []

def productAdd (x y : EvmStmt) (j i k : Nat) :=
  mulArgs x y (readSlot j) (readSlot (j+1)) :: addCodePair i k

theorem product_add (e : Env) (hr : 5 < e.rank) {c : Vec} (ha : Small a) (hb : Small b)
    (hc : Small c) {x y : EvmStmt} (hi : GoodPair i) (hj : GoodPair j) (hk : GoodPair k)
    (ne : i+1 ≠ k) (m : View v F) (u : ScPair v j b) (w : ScPair v i c)
    (hl : CallArg e F x (half a 0)) (hh : CallArg e F y (half a 4)) :
    From e F (View (setPair v k (Reference.add c (Reference.mul a b))))
      (seqList (productAdd x y j i k)) := by
  refine hoare_seq (mul_args e hr ha hb hl hh
    (slot_arg e m hj.1 (congrArg Prod.fst u)) (slot_arg e m hj.2 (congrArg Prod.snd u))) ?_
  apply C80.start
  intro g ⟨keep,out⟩
  exact add_pair e (by omega) hc (mul_small a b) hi hk ne (m.mul keep) w out

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.sub_pair
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.add_pair
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.product_add
