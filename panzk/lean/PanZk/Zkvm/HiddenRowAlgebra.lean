-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.HiddenWordBits
import PanZk.Zkvm.HiddenQuad

/-! The flat, unsplit word systems used by the SemVM hiding batch.
The low six variables name a bit, then come the row and lane variables.
The transpose uses only public circuit coefficients and the outer point. -/

namespace PanZk.Zkvm.HiddenRowAlgebra
open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open WordCompile HiddenWordBits HiddenAligned SemVmLinks
set_option autoImplicit false

structure Region where
  h : AHost
  rows : List WordAndRow

def Region.k (q : Region) := 6 + lg q.rows.length
def Region.v (q : Region) := q.k + q.h.m

def row (q : Region) (j : Nat) := q.rows.getD (j / 64) ⟨WordLin.zero,WordLin.zero,WordLin.zero⟩
abbrev Side := WordAndRow → WordLin

variable {R : Type} [LawfulField R]

def bias (q : Region) (s : Side) (j : Nat) : R := bitVal ((s (row q j)).constWord.getLsbD (j%64))
def mat (q : Region) (s : Side) (x j : Nat) : R := coeff q.h (j%64) (s (row q j)).terms x

def side (nv : Nat) (W : Nat → Nat) (q : Region) (s : Side) (y : Nat) : R :=
  bitVal (((s (row q (y % 2^q.k))).eval (words nv q.h W (y / 2^q.k))).getLsbD (y % 2^q.k % 64))

def constant (q : Region) (s : Side) (r : List R) := mle (bias q s) (r.take q.k)
def weight (q : Region) (s : Side) (r : List R) (x : Nat) := mle (mat q s x) (r.take q.k)
def lanePoint (q : Region) (r : List R) := (r.take q.v).drop q.k

def folded (nv : Nat) (W : Nat → Nat) (q : Region) (r : List R) :=
  hostTab nv q.h (lanePoint q r) (PointerLink.One.bits W)

omit [LawfulField R] in
theorem lane_len {q : Region} {r : List R} (hr : q.v ≤ r.length) : (lanePoint q r).length = q.h.m := by
  rw [lanePoint, List.length_drop, List.length_take, Nat.min_eq_left hr, Region.v, Nat.add_sub_cancel_left]

theorem transpose (h2 : Char2 R) (nv : Nat) (W : Nat → Nat) (q : Region) (s : Side) (r : List R)
    (hr : q.v ≤ r.length) :
    mle (side nv W q s) (r.take q.v) = add (constant q s r)
      (sumTo (fun x => mul (weight q s r x) (folded nv W q r x)) (2^q.h.stride)) := by
  have hk : q.k ≤ q.v := Nat.le_add_right _ _
  have hlen : (r.take q.k).length = q.k := by simp [Nat.min_eq_left (Nat.le_trans hk hr)]
  have split : r.take q.v = r.take q.k ++ lanePoint q r := by
    unfold lanePoint
    conv => lhs; rw [← List.take_append_drop q.k (r.take q.v), List.take_take, Nat.min_eq_left hk]
  have lo (u : Nat) :
      mle (fun j => side nv W q s (j + 2^q.k * u)) (r.take q.k) =
        add (constant q s r) (sumTo (fun x => mul (weight q s r x) (segment nv q.h W u x)) (2^q.h.stride)) := by
    calc
      _ = mle (fun j => add (bias q s j)
          (sumTo (fun x => mul (mat q s x j) (segment nv q.h W u x)) (2^q.h.stride))) (r.take q.k) := by
        refine mle_congr _ fun j hj => ?_
        rw [hlen] at hj
        rw [side, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
          Nat.div_eq_of_lt hj, Nat.zero_add]
        exact affine h2 nv q.h W u (j%64) (Nat.mod_lt _ (by decide)) _
      _ = _ := by
        rw [mle_add, mle_sumTo (fun x j => mul (mat q s x j) (segment nv q.h W u x))]
        simp only [mle_scale_right,constant,weight]
  rw [split, Twist.mle_append, hlen]
  simp only [lo]
  rw [mle_add, mle_const, mle_sumTo (fun x u => mul (weight q s r x) (segment nv q.h W u x))]
  exact congrArg (add _) (sumTo_congr _ fun x _ => mle_scale _ _ _)

structure Triple (R : Type) where
  a : R
  b : R
  c : R

def Triple.gate (u : Triple R) := add (mul u.a u.b) u.c
def Triple.vals (u : Triple R) := [u.a,u.b,u.c]

def truth (nv : Nat) (W : Nat → Nat) (q : Region) (r : List R) : Triple R :=
  ⟨mle (side nv W q WordAndRow.a) (r.take q.v), mle (side nv W q WordAndRow.b) (r.take q.v),
   mle (side nv W q WordAndRow.c) (r.take q.v)⟩

def defect (nv : Nat) (W : Nat → Nat) (q : Region) (x : Nat) : R :=
  if x < 2^q.v then
    add (mul (side nv W q WordAndRow.a x) (side nv W q WordAndRow.b x)) (side nv W q WordAndRow.c x)
  else zero

theorem defect_nonzero (h2 : Char2 R) (nv : Nat) (W : Nat → Nat) (q : Region) (u : Nat) (hu : u < 2^q.h.m)
    (a : WordAndRow) (ha : a ∈ q.rows) (bad : ¬ a.Sat (words nv q.h W u)) :
    ∃ x, x < 2^q.v ∧ (defect nv W q x : R) ≠ zero := by
  obtain ⟨i,hi,eq⟩ := List.getElem_of_mem ha
  apply Classical.byContradiction
  intro hn
  apply bad
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  let j := i * 64 + b
  have hj : j < 2^q.k := by
    have := le_two_pow_lg q.rows.length
    unfold Region.k
    rw [Nat.pow_add]
    unfold j; omega
  have hx : j + 2^q.k * u < 2^q.v := by
    rw [Region.v,Nat.pow_add]
    have := Nat.mul_le_mul_left (2^q.k) hu
    rw [Nat.mul_succ] at this; omega
  have hz : (defect nv W q (j + 2^q.k*u) : R) = zero :=
    Classical.byContradiction fun ne => hn ⟨_,hx,ne⟩
  have hr : row q j = a := by
    simp [row, show j / 64 = i by unfold j; omega,List.getD_eq_getElem?_getD,hi,eq]
  simp only [defect, hx, ite_true, side, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hj, Nat.zero_add, hr,
    show j%64 = b by unfold j; omega, bitVal_mul, ← bit_xor h2] at hz
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero]
  exact HiddenPlacement.bitVal_inj (R := R) hz

#assert_std_axioms lane_len transpose defect_nonzero
end PanZk.Zkvm.HiddenRowAlgebra
