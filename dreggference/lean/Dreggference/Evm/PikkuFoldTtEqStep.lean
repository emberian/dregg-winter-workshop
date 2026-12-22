-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldTtEqWrite
import Dreggference.Evm.PikkuFoldTtSplit

/-! Advance one pass of the in-place equality-table split, with a precise frame for preceding and unvisited cells. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 550000


def eqBump := setVar 135 (eAdd (getVar 135) (pushNat 1))
def eqOne := seqList (eqLoadOps ++ (eqMul :: (eqWriteOps ++ [eqBump])))
def EqRest (F : Mem) (j n : Nat) (G : Mem) :=
  ∀ i, TerminalSlot i → (i < 135 ∨ 138 ≤ i) → (i < 478 ∨ 480 ≤ i) →
    (i < eqSlot+2*j ∨ eqSlot+2*j+2 ≤ i) →
    (i < eqSlot+2*(j+n) ∨ eqSlot+2*(j+n)+2 ≤ i) → reg G i = reg F i

structure EqUpdate (F : Mem) (j n : Nat) (v r : Vec) (G : Mem) : Prop where
  frame : EqRest F j n G
  pos : reg G 135 = j+1
  low : AtK G (eqSlot+2*j) (Reference.sub v (Reference.mul v r))
  high : AtK G (eqSlot+2*(j+n)) (Reference.mul v r)

variable {F G B : Mem} {j n : Nat} {v r : Vec}

theorem eq_tail (e : Env) (hr : 5 < e.rank) (hn : n ≤ 8) (hj : j < n)
    (hv : Small v) (q : reg F 135 = j) :
    Exec e (fun g => EqLoaded F j n v r g ∧ AtK g 46 (Reference.mul v r))
      (EqUpdate F j n v r) (seqList (eqWriteOps ++ [eqBump])) := by
  apply C80.start
  rintro G ⟨g,p⟩
  let z := Reference.mul v r
  let dst := eqSlot+2*(j+n)
  let A := upperMem G (j+n) z
  have dz : 572 ≤ dst ∧ dst+1 < 604 := by unfold dst eqSlot;omega
  have sz : Small z := mul_small _ _
  have ak (i : Nat) (l : i < dst ∨ dst+2 ≤ i) : reg A i = reg G i :=
    (other _ _ (by change i ≠ dst+1;omega)).trans (other _ _ (by change i ≠ dst;omega))
  have upper : AtK A dst z := AtK.ofHalves
    ((other _ _ (by change dst ≠ dst+1;omega)).trans (same _ _ (pack_lt sz 0))) (same _ _ (pack_lt sz 4))
  have old : AtK A 478 v := g.old.move (ak _ (by omega)) (ak _ (by omega))
  have cur : AtK A 46 z := p.move (ak _ (by omega)) (ak _ (by omega))
  have off := (ak 136 (by omega)).trans g.lo
  have up := eq_upper_run e (by omega) g.hi p
  refine chain (xs := upperOps) (y := call4 true (getVar 478) (getVar 46))
    (ys := (lowerHalf 0).tail ++ (lowerHalf 1 ++ [eqBump])) up ?_
  refine chain (xs := lowerHalf 0 ++ lowerHalf 1) (y := eqBump) (ys := [])
    (lower_pair e (by omega) hv sz (by omega) off old cur) ?_
  apply C80.start
  rintro H ⟨h,low⟩
  have t : reg H 135 = j :=
    (h _ (by decide) (by unfold eqSlot;omega) (by unfold eqSlot;omega)).trans
      ((ak _ (by omega)).trans ((g.frame _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans q))
  have u : Pushes e.ctx.calldata H (getVar 135) j := by rw [← t];exact readWord (by decide)
  refine doneWith (putWord e (by decide : 135 < 2300)
    (plusPush u (constPush 1 (by decide)) (by omega))) ?_
  have sep : eqSlot+2*j+2 ≤ dst := by unfold dst;omega
  have high : AtK H dst z := upper.move
    (h _ (.inr (.inr (by omega))) (by omega) (by omega))
    (h _ (.inr (.inr (by omega))) (by omega) (by omega))
  refine ⟨?_,same _ _ (by omega),low.move (other _ _ (by unfold eqSlot;omega))
    (other _ _ (by unfold eqSlot;omega)),high.move (other _ _ (by omega)) (other _ _ (by omega))⟩
  intro i hi l c b d
  exact (other _ _ (by omega)).trans ((h i hi (by omega) (by omega)).trans
    ((ak i d).trans (g.frame i hi (by omega) (by omega) (by omega) (by omega))))

theorem eq_one (e : Env) (hr : 5 < e.rank) (hn : n ≤ 8) (hj : j < n)
    (hv : Small v) (hs : Small r) (q : reg F 135 = j) (t : reg F 26 = n)
    (a : AtK F (eqSlot+2*j) v) (b : AtK F 474 r) :
    From e F (EqUpdate F j n v r) eqOne :=
  chain (xs := eqLoadOps) (y := eqMul) (ys := eqWriteOps ++ [eqBump])
    (eq_load e hn hj q t a b)
    (hoare_cons (eq_multiply e hr hv hs) (eq_tail e hr hn hj hv q))

def EqKeep (F G : Mem) :=
  ∀ i, TerminalSlot i → (i < 135 ∨ 138 ≤ i) → (i < 478 ∨ 480 ≤ i) →
    (i < eqSlot ∨ eqSlot+32 ≤ i) → reg G i = reg F i

def EqTable (ps : Array Vec) (s n : Nat) (F : Mem) :=
  ∀ j, j < 2^n → AtK F (eqSlot+2*j) (ttWeight ps s n j)

def Splitting (base : Mem) (ps : Array Vec) (s n j : Nat) (F : Mem) :=
  EqKeep base F ∧ ∀ i, i < 2^n →
    if i < j then AtK F (eqSlot+2*i) (ttWeight ps s (n+1) i) ∧
      AtK F (eqSlot+2*(i+2^n)) (ttWeight ps s (n+1) (i+2^n))
    else AtK F (eqSlot+2*i) (ttWeight ps s n i)

theorem eq_next (e : Env) (hr : 5 < e.rank) (ps : Array Vec) (s : Nat)
    (l : ps[4*s+n]?.getD Reference.zero = r) (hs : Small r)
    (hn : n < 4) (len : reg B 26 = 2^n) (pt : AtK B 474 r)
    (hj : j < 2^n) (q : reg F 135 = j) (p : Splitting B ps s n j F) :
    From e F (fun H => reg H 135 = j+1 ∧ Splitting B ps s n (j+1) H) eqOne := by
  have le : 2^n ≤ 8 := Nat.pow_le_pow_right (by decide) (by omega : n ≤ 3)
  have a := p.2 _ hj
  rw [ite_eq_right (Nat.lt_irrefl j)] at a
  have t := (p.1 26 (by decide) (by decide) (by decide) (by decide)).trans len
  have b := pt.move (p.1 _ (by decide) (by decide) (by decide) (by decide))
    (p.1 _ (by decide) (by decide) (by decide) (by decide))
  refine hoare_weaken (fun _ z => z) (imply ?_) (fun _ z => z)
    (eq_one e hr le hj (tt_small _ _ _ _) hs q t a b)
  intro H z
  refine ⟨z.pos,fun i hi w y u => (z.frame i hi w y (by omega) (by omega)).trans (p.1 i hi w y u),?_⟩
  intro i hi
  by_cases eq : i = j
  · subst i
    rw [ite_eq_left (by omega),(tt_children ps s n j hj l hs).1,(tt_children ps s n j hj l hs).2]
    exact ⟨z.low,z.high⟩
  · have u := p.2 i hi
    have keep (k : Nat) (a : k = eqSlot+2*i ∨ k = eqSlot+2*(i+2^n)) {w : Vec}
        (v : AtK F k w) : AtK H k w := by
      unfold eqSlot at a
      apply v.move <;> apply z.frame <;> (try simp only [TerminalSlot,eqSlot]) <;> omega
    by_cases r : i < j
    · rw [ite_eq_left r] at u
      rw [ite_eq_left (by omega)]
      exact ⟨keep _ (.inl rfl) u.1,keep _ (.inr rfl) u.2⟩
    · rw [ite_eq_right r] at u
      rw [ite_eq_right (by omega)]
      exact keep _ (.inl rfl) u

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.eq_one
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.eq_next
