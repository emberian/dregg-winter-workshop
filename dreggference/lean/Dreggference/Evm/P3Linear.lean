-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.NativePaymentSound

/-!
# The transposed weights of an affine gate system

`NativePaymentSound.Laws` asks, for a `Program`, that the projected gate
endpoint be a fixed linear reading of the committed table: weights `weight`
and a constant with

  project (actual P z u) g e + constant u g e = Σ_i weight u g e i * table i.

This file builds a `Program` from any gate system whose three sides, endpoint
masks and round masks are affine in the table, and proves both laws for it.
The weights are not chosen. `Affine.program` sets `weight u g e i` to the
linear part of the endpoint on the table that is one at `i` and zero
elsewhere, which is the only value the law permits, and `Affine.laws` shows
that this reading is right for every table, point and pair of challenges.

What a verifier computes at the end of the wiring sumcheck is the multilinear
extension of these weights at its own point. That a particular evaluator
returns that value is a statement about the evaluator and is not made here.
-/
namespace Dreggference.Evm.P3Linear
set_option autoImplicit false
open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dreggference.Evm.NativePaymentSound
variable {R : Type} [LawfulIntegralDomain R]

/-- The table with a one at `i`. -/
def unit (i : Nat) : Nat → R := fun j => if j = i then one else zero

/-- Additive, homogeneous, and a function of the first `N` entries only. -/
structure Linear (N : Nat) (L : (Nat → R) → R) : Prop where
  plus : ∀ s t, L (fun i => add (s i) (t i)) = add (L s) (L t)
  scale : ∀ k t, L (fun i => mul k (t i)) = mul k (L t)
  near : ∀ s t, (∀ i, i < N → s i = t i) → L s = L t

variable {N : Nat} {F G : (Nat → R) → R}

theorem Linear.atZero (h : Linear N F) : F (fun _ => zero) = zero := by
  have e : (fun _ : Nat => add (zero : R) zero) = fun _ => zero := funext fun _ => add_zero _
  have twice := h.plus (fun _ => zero) (fun _ => zero)
  rw [e] at twice
  exact (add_left_cancel ((add_zero _).trans twice)).symm

/-- A linear reading is the sum of its values on unit tables. -/
theorem Linear.spread (h : Linear N F) (t : Nat → R) :
    F t = sumTo (fun i => mul (F (unit i)) (t i)) N := by
  have step : ∀ k, F (fun i => if i < k then t i else zero) =
      sumTo (fun i => mul (F (unit i)) (t i)) k := by
    intro k
    induction k with
    | zero =>
      have e : (fun i => if i < 0 then t i else zero) = fun _ => (zero : R) :=
        funext fun i => by simp
      rw [e, h.atZero]
      rfl
    | succ k ih =>
      have e : (fun i => if i < k + 1 then t i else zero) =
          fun i => add (if i < k then t i else zero) (mul (t k) (unit k i)) := by
        funext i
        unfold unit
        by_cases a : i < k
        · rw [ite_eq_left a, ite_eq_left (show i < k + 1 by omega),
            ite_eq_right (show ¬ i = k by omega), mul_zero, add_zero]
        · by_cases b : i = k
          · subst b
            rw [ite_eq_right a, ite_eq_left (show i < i + 1 by omega), ite_eq_left rfl, mul_one,
              zero_add]
          · rw [ite_eq_right a, ite_eq_right (show ¬ i < k + 1 by omega), ite_eq_right b,
              mul_zero, add_zero]
      rw [e, h.plus, h.scale, ih, mul_comm (t k)]
      rfl
  rw [← step N]
  exact h.near _ _ fun i hi => (ite_eq_left hi).symm

theorem Linear.null : Linear N (fun _ : Nat → R => zero) :=
  ⟨fun _ _ => (add_zero _).symm, fun k _ => (mul_zero k).symm, fun _ _ _ => rfl⟩

theorem Linear.coord {s : Nat} (hs : s < N) : Linear N (fun t : Nat → R => t s) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ h => h s hs⟩

theorem Linear.sum (hf : Linear N F) (hg : Linear N G) : Linear N (fun t => add (F t) (G t)) :=
  ⟨fun s t => by rw [hf.plus, hg.plus, add_add_add_comm],
   fun k t => by rw [hf.scale, hg.scale, left_distrib],
   fun s t h => by rw [hf.near s t h, hg.near s t h]⟩

theorem Linear.times (c : R) (hf : Linear N F) : Linear N (fun t => mul c (F t)) :=
  ⟨fun s t => by rw [hf.plus, left_distrib],
   fun k t => by rw [hf.scale, ← mul_assoc, ← mul_assoc, mul_comm c k],
   fun s t h => by rw [hf.near s t h]⟩

theorem Linear.timesRight (c : R) (hf : Linear N F) : Linear N (fun t => mul (F t) c) := by
  have e : (fun t => mul (F t) c) = fun t => mul c (F t) := funext fun t => mul_comm _ _
  rw [e]
  exact hf.times c

theorem Linear.ofMle {v : Nat → (Nat → R) → R} (hv : ∀ j, Linear N (v j)) (u : List R) :
    Linear N (fun t => mle (fun j => v j t) u) := by
  refine ⟨fun s t => ?_, fun k t => ?_, fun s t h => ?_⟩
  · have e : (fun j => v j fun i => add (s i) (t i)) = fun j => add (v j s) (v j t) :=
      funext fun j => (hv j).plus s t
    rw [e, mle_add]
  · have e : (fun j => v j fun i => mul k (t i)) = fun j => mul k (v j t) :=
      funext fun j => (hv j).scale k t
    rw [e, mle_scale]
  · have e : (fun j => v j s) = fun j => v j t := funext fun j => (hv j).near s t h
    rw [e]

theorem Linear.total {α : Type} {f : α → (Nat → R) → R} : ∀ xs : List α,
    (∀ x ∈ xs, Linear N (f x)) → Linear N (fun t => (xs.map (f · t)).foldr add zero)
  | [], _ => Linear.null
  | x :: xs, h =>
    (h x List.mem_cons_self).sum (Linear.total xs fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem Linear.coeffs (x : R) : ∀ cs : List ((Nat → R) → R), (∀ f ∈ cs, Linear N f) →
    Linear N (fun t => UniPoly.evalCoeffs (cs.map (· t)) x)
  | [], _ => Linear.null
  | c :: cs, h =>
    (h c List.mem_cons_self).sum
      ((Linear.coeffs x cs fun f hf => h f (List.mem_cons_of_mem _ hf)).times x)

/-- A packet whose constant and higher coefficients are read from the table. -/
abbrev Mask (R : Type) := ((Nat → R) → R) × List ((Nat → R) → R)

def Mask.packet (m : Mask R) (t : Nat → R) : Packet R := ⟨m.1 t, m.2.map (· t)⟩

def Mask.Linear (N : Nat) (m : Mask R) : Prop := P3Linear.Linear N m.1 ∧ ∀ f ∈ m.2, P3Linear.Linear N f

theorem Mask.Linear.eval {m : Mask R} (h : m.Linear N) (x : R) :
    P3Linear.Linear N (fun t => (expand (m.packet t) zero).eval x) :=
  h.1.sum (((Linear.null.sum (Linear.coeffs one m.2 h.2)).sum
    ((Linear.coeffs x m.2 h.2).times x)).times x)

theorem Linear.ofBlind {m : Nat → Mask R} (hm : ∀ i, (m i).Linear N) :
    ∀ (u : List R) (i : Nat) (S : (Nat → R) → R), Linear N S →
      Linear N (fun t => blind (fun i => (m i).packet t) i (S t) u)
  | [], _, _, hS => hS
  | x :: xs, i, S, hS =>
    Linear.ofBlind hm xs (i + 1) (fun t => add (mul (S t) x) ((expand ((m i).packet t) zero).eval x))
      ((hS.timesRight x).sum ((hm i).eval x))

/-- A gate system with affine sides and table-borne masks. Gate `i` has
sides `ca i + la i t`, `cb i + lb i t` and `cc i + lc i t` on table `t`. -/
structure Affine (R : Type) where
  ca : Nat → R
  cb : Nat → R
  cc : Nat → R
  la : Nat → (Nat → R) → R
  lb : Nat → (Nat → R) → R
  lc : Nat → (Nat → R) → R
  mua : (Nat → R) → R
  mub : (Nat → R) → R
  muc : (Nat → R) → R
  masks : Nat → Mask R

namespace Affine

/-- The part of the projected endpoint that moves with the table. -/
def linear (A : Affine R) (u : List R) (g e : R) (t : Nat → R) : R :=
  let l := add (mul (u.headD zero) (u.headD zero)) (u.headD zero)
  add (add (add (mle (fun i => A.la i t) u) (mul l (A.mua t)))
      (mul g (add (add (mle (fun i => A.lb i t) u) (mul l (A.mub t)))
        (mul g (add (mle (fun i => A.lc i t) u) (mul l (A.muc t)))))))
    (mul e (blind (fun i => (A.masks i).packet t) 0 zero u))

/-- The part that does not. -/
def const (A : Affine R) (u : List R) (g : R) : R :=
  add (mle A.ca u) (mul g (add (mle A.cb u) (mul g (mle A.cc u))))

def program (A : Affine R) : Program R where
  gates t i := (add (A.ca i) (A.la i t), add (A.cb i) (A.lb i t), add (A.cc i) (A.lc i t))
  mu t := (A.mua t, A.mub t, A.muc t)
  masks t i := (A.masks i).packet t
  weight u g e i := A.linear u g e (unit i)
  constant u g _ := A.const u g

/-- Every table-dependent part reads the first `2^n` entries linearly, and
the round masks have the degrees the gate sumcheck sends. -/
structure Lawful (A : Affine R) (n : Nat) : Prop where
  la : ∀ i, Linear (2 ^ n) (A.la i)
  lb : ∀ i, Linear (2 ^ n) (A.lb i)
  lc : ∀ i, Linear (2 ^ n) (A.lc i)
  mua : Linear (2 ^ n) A.mua
  mub : Linear (2 ^ n) A.mub
  muc : Linear (2 ^ n) A.muc
  masks : ∀ i, (A.masks i).Linear (2 ^ n)
  degree : ∀ i, i < n → (A.masks i).2.length + 1 ≤ gateDeg i

theorem Lawful.linear {A : Affine R} {n : Nat} (h : A.Lawful n) (u : List R) (g e : R) :
    Linear (2 ^ n) (A.linear u g e) :=
  let l := add (mul (u.headD zero) (u.headD zero)) (u.headD zero)
  ((((Linear.ofMle h.la u).sum (h.mua.times l)).sum
    ((((Linear.ofMle h.lb u).sum (h.mub.times l)).sum
      (((Linear.ofMle h.lc u).sum (h.muc.times l)).times g)).times g)).sum
    ((Linear.ofBlind h.masks u 0 (fun _ => zero) Linear.null).times e))

private theorem regroup (a a' b b' c c' g : R) :
    add (add a a') (mul g (add (add b b') (mul g (add c c')))) =
      add (add a (mul g (add b (mul g c)))) (add a' (mul g (add b' (mul g c')))) := by
  rw [left_distrib g c c', add_add_add_comm b b', left_distrib g, add_add_add_comm a a']

/-- The projected endpoint of the program is its constant plus its linear part. -/
theorem project_actual (A : Affine R) (z : Nat → R) (u : List R) (g e : R) :
    project (actual A.program z u) g e = add (A.const u g) (A.linear u g e (logical z)) := by
  unfold project abc actual program Affine.linear Affine.const
  simp only [mle_add]
  rw [add_assoc (mle A.ca u), add_assoc (mle A.cb u), add_assoc (mle A.cc u), regroup, add_assoc]

/-- **Both laws hold for every lawful affine gate system**, at every table. -/
theorem laws (two : ∀ x : R, add x x = zero) (A : Affine R) (n : Nat) (h : A.Lawful n)
    (z : Nat → R) : Laws A.program z n where
  masks i hi := by
    show ((A.masks i).2.map _).length + 1 ≤ gateDeg i
    rw [List.length_map]
    exact h.degree i hi
  transpose u _ g e := by
    show add (project (actual A.program z u) g e) (A.const u g) = _
    rw [project_actual, add_comm (A.const u g), add_assoc, two, add_zero]
    exact (h.linear u g e).spread (logical z)

end Affine

end Dreggference.Evm.P3Linear

#print axioms Dreggference.Evm.P3Linear.Linear.spread
#print axioms Dreggference.Evm.P3Linear.Affine.laws
