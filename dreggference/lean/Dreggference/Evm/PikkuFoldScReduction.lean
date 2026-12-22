-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldScPoint

/-! The degree-two polynomial evaluated by the arithmetic part of one emitted round. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000


variable {F G : Mem} {v : Slots} {a b c r : Vec} {n : Nat}

def afterMinus (v : Slots) (c a b r : Vec) :=
  setPair (afterDiff v c a b) 26 (Reference.sub r Reference.one)

def afterInner (v : Slots) (c a b r : Vec) :=
  setPair (afterMinus v c a b r) 24 (innerValue c a b r)

def result (v : Slots) (c a b r : Vec) :=
  setPair (afterInner v c a b r) 17 (reduce2 c a b r)

def reduceCode := diffCode ++ (minusOne ++ (innerCode ++ finalCode))

theorem afterDiff_eq (v : Slots) (c a b : Vec) (j : Nat)
    (hj : j < 24 ∨ 26 ≤ j ∧ j < 474 ∨ 480 ≤ j) : afterDiff v c a b j = v j := by
  dsimp only [afterDiff,setPair]
  repeat rw [setv_ne _ _ (by omega)]

theorem afterMinus_eq (v : Slots) (c a b r : Vec) (j : Nat)
    (hj : j < 24 ∨ 28 ≤ j ∧ j < 474 ∨ 480 ≤ j) : afterMinus v c a b r j = v j := by
  unfold afterMinus setPair
  rw [setv_ne _ _ (by omega),setv_ne _ _ (by omega),afterDiff_eq _ _ _ _ _ (by omega)]

theorem afterInner_eq (v : Slots) (c a b r : Vec) (j : Nat)
    (hj : j < 24 ∨ 28 ≤ j ∧ j < 474 ∨ 480 ≤ j) : afterInner v c a b r j = v j := by
  unfold afterInner setPair
  rw [setv_ne _ _ (by omega),setv_ne _ _ (by omega),afterMinus_eq _ _ _ _ _ _ hj]

theorem result_eq (v : Slots) (c a b r : Vec) (j : Nat)
    (hj : j ≤ 16 ∨ 19 ≤ j ∧ j < 24 ∨ 28 ≤ j ∧ j < 474 ∨ 480 ≤ j) :
    result v c a b r j = v j := by
  unfold result setPair
  rw [setv_ne _ _ (by omega),setv_ne _ _ (by omega),afterInner_eq _ _ _ _ _ _ (by omega)]

theorem reduce_run (e : Env) (hr : 5 < e.rank) (hn : n < 20) (idx : v 22 = n)
    (hc : Small c) (ha : Small a) (hb : Small b) (h : Small r)
    (pc : ScPair v 17 c) (pa : ScPair v 24 a) (pb : ScPair v 26 b)
    (pr : ScPair v (pointIdx n) r) :
    Exec e (View v) (View (result v c a b r)) (seqList reduceCode) := by
  let d := afterDiff v c a b
  let m := afterMinus v c a b r
  let u := afterInner v c a b r
  have rd : ScPair d (pointIdx n) r := by
    unfold ScPair d
    rw [afterDiff_eq _ _ _ _ _ (by unfold pointIdx pointSlot;omega),
      afterDiff_eq _ _ _ _ _ (by unfold pointIdx pointSlot;omega)]
    exact pr
  have ru : ScPair u (pointIdx n) r := by
    unfold ScPair u
    rw [afterInner_eq _ _ _ _ _ _ (by unfold pointIdx pointSlot;omega),
      afterInner_eq _ _ _ _ _ _ (by unfold pointIdx pointSlot;omega)]
    exact pr
  have dm : ScPair m 478 (diff1 c a) := by
    simp only [ScPair,m,afterMinus,afterDiff,setPair,setv,Nat.reduceEqDiff,↓reduceIte]
    rfl
  have au : ScPair u 474 a := by
    simp only [ScPair,u,afterInner,afterMinus,afterDiff,setPair,setv,Nat.reduceEqDiff,↓reduceIte]
    rfl
  have dh : ScPair d 24 (halfDiff c a b) := pair_set _ _ _
  have mh : ScPair m 24 (halfDiff c a b) := pair_keep (j := 26) dh _ (by decide)
  have mr : ScPair m 26 (Reference.sub r Reference.one) := pair_set _ _ _
  have ui : ScPair u 24 (innerValue c a b r) := pair_set _ _ _
  have di : d 22 = n := (afterDiff_eq _ _ _ _ _ (by decide)).trans idx
  have un : u 22 = n := (afterInner_eq _ _ _ _ _ _ (by decide)).trans idx
  unfold reduceCode
  refine compose (by exact List.cons_ne_nil _ _) (differences e hr hc ha hb pc pa pb) ?_
  refine compose (by exact List.cons_ne_nil _ _) (minus_one e (by omega) hn di h rd) ?_
  exact compose (by exact List.cons_ne_nil _ _) (inner_run e hr dm mr mh)
    (final_run e hr hn un ha h au ru ui)

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.reduce_run
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.result_eq
