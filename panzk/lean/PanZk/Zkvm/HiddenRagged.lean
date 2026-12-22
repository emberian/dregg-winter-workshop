-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.HiddenRowAlgebra

/-! The ragged outer sum. A short region occupies the zero suffix of the
largest row cube. Pad A and C by zero and repeat B, so exactly one suffix
selector survives in each product. This keeps the individual degree three. -/

namespace PanZk.Zkvm.HiddenRagged
open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Piop.PointerLink (ind placed mle_placed)
open Dsig.Spine (rlc)
open HiddenRowAlgebra WordCompile SemVmLinks

set_option autoImplicit false
variable {R : Type} [LawfulField R]

def height (qs : List Region) := maxOf (qs.map Region.v)
def width (qs : List Region) := maxOf (qs.map fun q => q.h.stride)

theorem fits {q : Region} {qs : List Region} (h : q ∈ qs) :
    q.v ≤ height qs ∧ q.h.stride ≤ width qs :=
  ⟨le_maxOf _ _ (List.mem_map.mpr ⟨q,h,rfl⟩), le_maxOf _ _ (List.mem_map.mpr ⟨q,h,rfl⟩)⟩

def repeatLow (n : Nat) (f : Nat → R) (x : Nat) := f (x % 2^n)
def suffix (q : Region) (r : List R) := mle (ind 0) (r.drop q.v)

theorem pad_eval (q : Region) (r : List R) (h : q.v ≤ r.length) (f : Nat → R) :
    mle (placed q.v 0 f) r = mul (mle f (r.take q.v)) (suffix q r) := by
  have e := mle_placed q.v 0 f (r.take q.v) (r.drop q.v) (by simp [Nat.min_eq_left h]) (Nat.dvd_zero _)
  rw [List.take_append_drop, Nat.zero_div] at e
  exact e

theorem repeat_eval (q : Region) (r : List R) (h : q.v ≤ r.length) (f : Nat → R) :
    mle (repeatLow q.v f) r = mle f (r.take q.v) := by
  conv => lhs; rw [← List.take_append_drop q.v r, Twist.mle_append, List.length_take, Nat.min_eq_left h]
  refine Eq.trans ?_ (mle_const (mle f (r.take q.v)) (r.drop q.v))
  apply mle_congr
  intro u _
  refine mle_congr _ fun x hx => ?_
  rw [List.length_take, Nat.min_eq_left h] at hx
  rw [repeatLow, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]

def terms (nv : Nat) (W : Nat → Nat) (τ : List R) (α : R) : R → List Region → List (Term R)
  | _, [] => []
  | a, q::qs =>
    (a, [Factor.full (eqTab τ), Factor.full (placed q.v 0 (side nv W q WordAndRow.a)),
      Factor.full (repeatLow q.v (side nv W q WordAndRow.b))]) ::
    (a, [Factor.full (eqTab τ), Factor.full (placed q.v 0 (side nv W q WordAndRow.c))]) ::
    terms nv W τ α (mul a α) qs

theorem valid (nv : Nat) (W : Nat → Nat) (τ : List R) (α a : R) (qs : List Region) :
    TermsValid (terms nv W τ α a qs) ∧ ∀ t ∈ terms nv W τ α a qs, ∀ i, termDeg t i ≤ 3 := by
  induction qs generalizing a with
  | nil => simp [terms,TermsValid]
  | cons q qs ih =>
    obtain ⟨hv, hd⟩ := ih (mul a α)
    constructor
    · intro t ht f hf
      rw [terms,List.mem_cons,List.mem_cons] at ht
      rcases ht with rfl | rfl | ht
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
        rcases hf with rfl | rfl | rfl <;> exact Factor.full_valid _
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
        rcases hf with rfl | rfl <;> exact Factor.full_valid _
      · exact hv t ht f hf
    · intro t ht i
      rw [terms,List.mem_cons,List.mem_cons] at ht
      rcases ht with rfl | rfl | ht
      · simp [termDeg,Factor.full]
      · simp [termDeg,Factor.full]
      · exact hd _ ht _

def projected (nv : Nat) (W : Nat → Nat) (τ : List R) (q : Region) := mle (defect nv W q) τ

theorem cube (nv : Nat) (W : Nat → Nat) (τ : List R) (α a : R) (qs : List Region) :
    cubeSum (terms nv W τ α a qs) τ.length = mul a (rlc α (qs.map (projected nv W τ))) := by
  induction qs generalizing a with
  | nil => simp [terms,cubeSum,evalTerms,rlc,UniPoly.evalCoeffs,LawfulCommRing.mul_zero,
      sumTo_eq_zero _ (fun _ _ => rfl)]
  | cons q qs ih =>
    let rest := terms nv W τ α (mul a α) qs
    have eq (x : Nat) : evalTerms (terms nv W τ α a (q::qs)) x =
        add (mul a (mul (eqTab τ x) (defect nv W q x))) (evalTerms rest x) := by
      simp only [terms, evalTerms,prodAt,Factor.full,mul_one,placed,Nat.zero_le,true_and,
        Nat.zero_add,Nat.sub_zero,repeatLow,defect,rest]
      by_cases hx : x < 2^q.v
      · simp only [hx,ite_true,Nat.mod_eq_of_lt hx]; field_alg
      · simp [hx,LawfulCommRing.mul_zero,zero_mul,zero_add]
    have ih' := ih (mul a α)
    unfold cubeSum at ih' ⊢
    rw [sumTo_congr _ (fun x _ => eq x),sumTo_add,sumTo_mul_left,sum_eq_mul_eq_mle]
    unfold rest
    rw [ih']
    simp only [List.map_cons,projected,rlc,UniPoly.evalCoeffs]
    field_alg

def answer (nv : Nat) (W : Nat → Nat) (τ r : List R) (q : Region) : R :=
  mul (mul (mle (eqTab τ) r) (suffix q r)) (truth nv W q r).gate

theorem terminal (nv : Nat) (W : Nat → Nat) (τ r : List R) (α a : R) (qs : List Region)
    (hr : ∀ q ∈ qs, q.v ≤ r.length) :
    evalMle (terms nv W τ α a qs) r = mul a (rlc α (qs.map (answer nv W τ r))) := by
  induction qs generalizing a with
  | nil => exact (LawfulCommRing.mul_zero a).symm
  | cons q qs ih =>
    have h := hr q List.mem_cons_self
    simp only [terms,evalMle,prodMle,Factor.full,mul_one,pad_eval q r h,repeat_eval q r h,
      ih (mul a α) (fun x hx => hr x (List.mem_cons_of_mem _ hx)),List.map_cons,rlc,UniPoly.evalCoeffs,
      answer,truth,Triple.gate]
    field_alg

theorem alpha_count [DecidableEq R] (S : List R) (hS : S.Nodup) (xs : List R) (x : R) (hx : x ∈ xs)
    (hne : x ≠ zero) : (S.filter fun α => decide (rlc α xs = zero)).length ≤ xs.length - 1 := by
  have zeros (α : R) (n : Nat) : rlc α (List.replicate n zero) = zero := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change add zero (mul α (rlc α (List.replicate n zero))) = _
      rw [ih, LawfulCommRing.mul_zero,zero_add]
  have hne' : List.replicate xs.length zero ≠ xs := fun e =>
    hne (List.mem_replicate.mp (e.symm ▸ hx : x ∈ List.replicate xs.length zero)).2
  simpa only [zeros,List.length_replicate] using
    Dsig.Spine.batch_bad_challenges_le _ _ (List.length_replicate) hne' S hS

#assert_std_axioms fits pad_eval repeat_eval valid cube terminal alpha_count
end PanZk.Zkvm.HiddenRagged
