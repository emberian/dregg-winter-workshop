-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldSampleSwap

/-! From the first accepted candidate through the two loads, swap, item store and loop counter. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000


structure Round (s t k : Nat) (a : Vec) (n : Nat) (F : Mem) : Prop where
  seed : reg F 32 = s
  nonce : reg F 33 = t
  layout : Layout a k F
  cursor : Cursor s t n F
  index : reg F 28 = k
  paths : path s t k = some (a,n)

def Outer (s t : Nat) (F : Mem) :=
  ∃ k a n, k ≤ 80 ∧ Round s t k a n F

def permRead (i : Nat) :=
  eAnd (eShr (eMload (eAdd (pushNat permBase) (getVar i))) (pushNat 248)) (pushNat 0xff)

def chooseCode := [setVar 38 (eAdd (getVar 28) (getVar 37)),
  setVar 39 (permRead 28),setVar 40 (permRead 38)]

def advance := setVar 28 (eAdd (getVar 28) (pushNat 1))

variable {k s t n j : Nat} {F G : Mem} {a : Vec}

theorem read_perm (e : Env) (h : Layout a k F) (i : Nat) (hi : i = 28 ∨ i = 38)
    (idx : reg F i = j) (hj : j < 256) :
    prun e.ctx.calldata (permRead i) (F,[]) = some (F,[get a j]) := by
  have off : permBase+j = wadd permBase (reg F i) := by
    rw [idx,wadd_small (by unfold permBase; omega)]
  rw [← h.perm j hj, ← readByte,off]
  rcases hi with rfl|rfl <;> rfl

theorem choose_run (e : Env) (h : Fixed G s t k F) (layout : Layout a k F)
    (hk : k < 80) (hj : j < 256) (pick : j = k + reg F 37) :
    Step e F (put (put (put F 38 j) 39 (get a k)) 40 (get a j)) (seqList chooseCode) := by
  let A := put F 38 j
  let B := put A 39 (get a k)
  have a28 : reg A 28 = k := (other _ _ (by decide)).trans h.index
  have b38 : reg B 38 = j :=
    (other _ _ (by decide)).trans (same _ _ (by omega))
  have lA : Layout a k A := layout.high (high_put _ _ (by decide))
  have lB : Layout a k B := lA.high (high_put _ _ (by decide))
  unfold chooseCode
  refine hoare_cons (assign e F (by decide) j ?_) ?_
  · have eq : j = wadd (reg F 28) (reg F 37) := by rw [h.index,wadd_small (by omega),pick]
    rw [eq]; rfl
  refine hoare_cons (assign e A (by decide) _ (read_perm e lA 28 (.inl rfl) a28 (by omega))) ?_
  exact assign e B (by decide) _ (read_perm e lB 38 (.inr rfl) b38 hj)

def commitCode := chooseCode ++ storeCode ++ [advance]

theorem commit_pick (e : Env) (r : Round s t k a n G) (hk : k < 80)
    (f : Found G s t k n F) : From e F (Outer s t) (seqList commitCode) := by
  obtain ⟨h,_,x,next,hit,c,rem⟩ := f
  let pick := k+x%(256-k)
  have hp : pick < 256 := by
    have := Nat.mod_lt x (show 0 < 256-k by omega)
    unfold pick; omega
  have ge : k ≤ pick := Nat.le_add_right _ _
  have eq : pick = k + reg F 37 := by rw [rem]
  let X := get a k
  let Y := get a pick
  let A := put F 38 pick
  let B := put A 39 X
  let C := put B 40 Y
  let D := exchanged C k pick X Y
  have l : Layout a k F := r.layout.high h.table
  have lC : Layout a k C :=
    ((l.high (high_put _ pick (by decide : 38 < 48))).high
      (high_put _ X (by decide : 39 < 48))).high (high_put _ Y (by decide))
  have fc : Fixed G s t k C :=
    ((h.write (i := 38) pick (by decide)).write (i := 39) X (by decide)).write Y (by decide)
  have cc : Cursor s t next C :=
    ((c.write (i := 38) pick (by decide)).write (i := 39) X (by decide)).write Y (by decide)
  have c38 : reg C 38 = pick :=
    (other _ _ (by decide)).trans ((other _ _ (by decide)).trans (same _ _ (by omega)))
  have c39 : reg C 39 = X := (other _ _ (by decide)).trans
    (same _ _ (Nat.lt_trans (l.bound k (by omega)) (by decide)))
  have c40 : reg C 40 = Y := same _ _ (Nat.lt_trans (l.bound pick hp) (by decide))
  have d28 := (exchange_low C k pick X Y 28 (by decide)).trans fc.index
  change reg D 28 = k at d28
  unfold commitCode
  rw [List.append_assoc]
  refine chain (xs := chooseCode) (y := storeCode.head (by decide))
    (ys := storeCode.tail ++ [advance]) (choose_run e h l hk hp eq) ?_
  refine chain (xs := storeCode) (y := advance) (ys := [])
    (store_run e C k pick X Y hk hp fc.index c38 c39 c40) ?_
  refine doneWith (assign e D (by decide) (k+1) ?_) ?_
  · have eq' : k+1 = wadd (reg D 28) 1 := by rw [d28,wadd_small (by omega)]
    rw [eq']; rfl
  · refine ⟨k+1, swap a k pick,next,hk,?_⟩
    have d : Layout (swap a k pick) (k+1) D := exchange_layout lC hk hp ge
    refine ⟨(other _ _ (by decide)).trans ((exchange_low _ _ _ _ _ _ (by decide)).trans fc.seed),
      (other _ _ (by decide)).trans ((exchange_low _ _ _ _ _ _ (by decide)).trans fc.nonce),
      d.high (high_put _ _ (by decide)),(exchange_cursor _ cc k pick X Y).write _ (by decide),
      same _ _ (by omega),?_⟩
    exact path_succ (a := (a,n)) (r := (x,next)) r.paths hit

end Dreggference.Evm.PikkuFoldSeam.Reference.C80

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.C80.choose_run
  Dreggference.Evm.PikkuFoldSeam.Reference.C80.commit_pick
