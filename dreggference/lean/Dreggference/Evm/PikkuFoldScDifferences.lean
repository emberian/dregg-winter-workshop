-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldScOperations

/-! The divided differences in the quadratic reduction. Register slots 474..479 alias the old trace table. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000


instance (j : Nat) : Decidable (Visible j) := by unfold Visible; infer_instance
instance (j : Nat) : Decidable (GoodPair j) := by unfold GoodPair; infer_instance

variable {F : Mem} {v : Slots} {i j : Nat} {a b c : Vec}

theorem pair_set (v : Slots) (j : Nat) (a : Vec) : ScPair (setPair v j a) j a := by
  unfold ScPair setPair
  rw [setv_ne _ _ (by omega),setv_same,setv_same]
  rfl

theorem pair_keep (p : ScPair v i a) (b : Vec) (h : i+1 < j ∨ j+1 < i) :
    ScPair (setPair v j b) i a := by
  unfold ScPair setPair
  rw [setv_ne _ _ (by omega),setv_ne _ _ (by omega),setv_ne _ _ (by omega),setv_ne _ _ (by omega)]
  exact p

theorem compose {e : Env} {u v w : Slots} {a b : List EvmStmt} (hb : b ≠ [])
    (p : Exec e (View u) (View v) (seqList a)) (q : Exec e (View v) (View w) (seqList b)) :
    Exec e (View u) (View w) (seqList (a ++ b)) := by
  cases b with
  | nil => contradiction
  | cons y ys => exact chain (xs := a) (y := y) (ys := ys) p q

def scaleCode := [
  seqList [setVar 32 (getVar 24),setVar 33 (getVar 25),setVar 34 (pushNat pkfInv2),.callFn 4],
  setVar 24 (getVar 46),setVar 25 (getVar 47)]

theorem scale_step (e : Env) (hr : 4 < e.rank) (ha : Small a) (p : ScPair v 24 a) :
    Exec e (View v) (View (setPair v 24 (scale a pkfInv2))) (seqList scaleCode) := by
  apply C80.start
  intro f m
  let A := put f 32 (half a 0)
  let B := put A 33 (half a 4)
  let C := put B 34 pkfInv2
  have l : reg f 24 = half a 0 := (m _ (by decide)).trans (congrArg Prod.fst p)
  have r : reg A 25 = half a 4 :=
    (other _ _ (by decide)).trans ((m _ (by decide)).trans (congrArg Prod.snd p))
  have u : InputsKept f C :=
    (((InputsKept.refl f).tmp (i := 32) (half a 0) (by decide)).tmp
      (i := 33) (half a 4) (by decide)).tmp _ (by decide)
  have hl : reg C 32 = half a 0 :=
    (other _ _ (by decide)).trans ((other _ _ (by decide)).trans (same _ _ (pack_lt ha 0)))
  have hh : reg C 33 = half a 4 := (other _ _ (by decide)).trans (same _ _ (pack_lt ha 4))
  have hx : reg C 34 = pkfInv2 := same _ _ (by decide)
  unfold scaleCode
  refine hoare_seq (hoare_cons (assign e f (by decide) (half a 0) (by rw [← l]; rfl))
    (hoare_cons (assign e A (by decide) (half a 4) (by rw [← r]; rfl))
      (hoare_cons (assign e B (by decide) pkfInv2 rfl) (scale_call e hr ha hl hh hx)))) ?_
  apply C80.start
  intro g ⟨keep,out⟩
  exact save_result e ((m.inputs u).mul keep) (scale_small a pkfInv2) (by decide : GoodPair 24) out

def diff1 (claim y0 : Vec) := Reference.sub (Reference.sub claim y0) y0
def diff2 (claim y0 y2 : Vec) := Reference.sub (Reference.sub y2 (Reference.sub claim y0)) (diff1 claim y0)
def halfDiff (claim y0 y2 : Vec) := scale (diff2 claim y0 y2) pkfInv2

def diffCode := scatter 24 474 ++ (subCode 17 24 476 ++ (subCode 476 24 478 ++
    (subCode 26 476 24 ++ (subCode 24 478 24 ++ scaleCode))))
def afterDiff (v : Slots) (c a b : Vec) :=
  let y := Reference.sub c a
  let d := diff1 c a
  let r := setPair (setPair (setPair v 474 a) 476 y) 478 d
  setPair (setPair (setPair r 24 (Reference.sub b y)) 24 (diff2 c a b)) 24 (halfDiff c a b)

theorem differences (e : Env) (hr : 5 < e.rank) (hc : Small c) (ha : Small a) (hb : Small b)
    (pc : ScPair v 17 c) (pa : ScPair v 24 a) (pb : ScPair v 26 b) :
    Exec e (View v) (View (afterDiff v c a b)) (seqList diffCode) := by
  let y := Reference.sub c a
  let u := setPair v 474 a
  let r := setPair u 476 y
  let w := setPair r 478 (diff1 c a)
  let z := setPair w 24 (Reference.sub b y)
  have hr' : 2 < e.rank := by omega
  have py : ScPair r 476 y := pair_set _ _ _
  have pd : ScPair w 478 (diff1 c a) := pair_set _ _ _
  have pa' : ScPair u 24 a := pair_keep pa _ (by decide)
  have pb' : ScPair w 26 b :=
    pair_keep (j := 478) (pair_keep (j := 476) (pair_keep (j := 474) pb _ (by decide)) _ (by decide))
      _ (by decide)
  unfold diffCode afterDiff
  refine compose (by exact List.cons_ne_nil _ _) (copy_pair e ha (by decide) (by decide : GoodPair 474)
    (by decide) pa) ?_
  refine compose (by exact List.cons_ne_nil _ _) (sub_pair e hr' hc ha (by decide) (by decide)
    (by decide : GoodPair 476) (by decide) (by decide)
    (pair_keep (j := 474) pc a (by decide)) pa') ?_
  refine compose (by exact List.cons_ne_nil _ _) (sub_pair e hr' (sub_small c a) ha (by decide) (by decide)
    (by decide : GoodPair 478) (by decide) (by decide) py
    (pair_keep (j := 476) pa' y (by decide))) ?_
  refine compose (by exact List.cons_ne_nil _ _) (sub_pair e hr' hb (sub_small c a) (by decide) (by decide)
    (by decide : GoodPair 24) (by decide) (by decide) pb'
    (pair_keep (j := 478) py (diff1 c a) (by decide))) ?_
  refine compose (by exact List.cons_ne_nil _ _) (sub_pair e hr' (sub_small b y) (sub_small y a) (by decide : GoodPair 24)
    (by decide) (by decide : GoodPair 24) (by decide) (by decide) (pair_set w _ _)
    (pair_keep (j := 24) pd (Reference.sub b y) (by decide))) ?_
  exact scale_step e (by omega) (sub_small (Reference.sub b y) (diff1 c a)) (pair_set z _ _)

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.scale_step
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.differences
