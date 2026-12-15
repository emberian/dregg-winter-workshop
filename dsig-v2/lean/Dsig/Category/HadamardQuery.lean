import Dsig.Category.HypergraphOptic

/-! Pull a product query through the existing unnormalised Walsh transform.
Coordinate k selects the halves of a vector of length 2^(k+1). -/
namespace Dsig.Category.HadamardQuery
open Dsig.Piop CommRingOps LawfulCommRing
variable {R : Type} [LawfulCommRing R]

def query (a b : Nat → R) : (k : Nat) → Vec R (hadDim k) → R
  | 0, x => x ⟨0, by simp [hadDim]⟩
  | k+1, x => add (mul (a k) (query a b k (fstVec x)))
                   (mul (b k) (query a b k (sndVec x)))

theorem linear (a b : Nat → R) (k : Nat) (x y : Vec R (hadDim k)) :
    query a b k (fun i => add (x i) (y i)) = add (query a b k x) (query a b k y) ∧
    query a b k (fun i => sub (x i) (y i)) = sub (query a b k x) (query a b k y) := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    have l := ih (fstVec x) (fstVec y)
    have r := ih (sndVec x) (sndVec y)
    constructor
    · simp only [query]
      unfold fstVec at l ⊢
      unfold sndVec at r ⊢
      rw [l.1, r.1, left_distrib, left_distrib, add_add_add_comm]
    · simp only [query]
      unfold fstVec at l ⊢
      unfold sndVec at r ⊢
      rw [l.2, r.2, mul_sub, mul_sub, sub_eq_add_neg, sub_eq_add_neg,
          add_add_add_comm, ← neg_add, ← sub_eq_add_neg]

/-- No divisions, including at Boolean points. -/
theorem pull (a b : Nat → R) (k : Nat) (x : Vec R (hadDim k)) :
    query a b k (hadamard k x) =
      query (fun i => add (a i) (b i)) (fun i => sub (a i) (b i)) k x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [hadamard, hadStep, query, fstVec_appendVec, sndVec_appendVec]
    rw [(linear a b k _ _).1, (linear a b k _ _).2, ih, ih,
        left_distrib, mul_sub, right_distrib, sub_mul, sub_eq_add_neg, sub_eq_add_neg]
    exact add_add_add_comm _ _ _ _

def mle (r : Nat → R) := query (fun i => sub one (r i)) r

theorem virtual (r : Nat → R) (k : Nat) (x : Vec R (hadDim k)) :
    mle r k (hadamard k x) =
      query (fun _ => one) (fun i => sub (sub one (r i)) (r i)) k x := by
  unfold mle
  rw [pull]
  simp only [sub_add_cancel]

def scale (c : Nat → R) : Nat → R
  | 0 => one
  | k+1 => mul (c k) (scale c k)

theorem normalize (b c t : Nat → R) (k : Nat) (x : Vec R (hadDim k))
    (hc : ∀ i < k, c i = add one (b i)) (ht : ∀ i < k, mul (c i) (t i) = b i) :
    query (fun _ => one) b k x = mul (scale c k) (mle t k x) := by
  unfold mle
  induction k with
  | zero => exact (one_mul _).symm
  | succ k ih =>
    have h := ht k (Nat.lt_succ_self _)
    have h' : mul (c k) (sub one (t k)) = one := by
      rw [mul_sub, mul_one, h, hc k (Nat.lt_succ_self _), add_comm, sub_eq_add_neg,
        add_comm (b k) one, add_assoc, add_right_neg, add_zero]
    have step (a u : R) : mul (mul (c k) (scale c k)) (mul a u) =
        mul (mul (c k) a) (mul (scale c k) u) := by
      rw [mul_assoc, ← mul_assoc (scale c k), mul_comm (scale c k) a, mul_assoc a, mul_assoc]
    have rec' := fun y => ih y (fun i hi => hc i (Nat.lt_succ_of_lt hi))
                                (fun i hi => ht i (Nat.lt_succ_of_lt hi))
    simp only [query, scale]
    rw [rec', rec', left_distrib, step, step, h', h]

end Dsig.Category.HadamardQuery

namespace Dsig.Category.HadamardQuery
open Dsig.Piop CommRingOps LawfulCommRing LawfulField
variable {F : Type} [LawfulField F]

def difference (r : Nat → F) (i : Nat) := sub (sub one (r i)) (r i)
def denominator (r : Nat → F) (i : Nat) := add one (difference r i)
def point (r : Nat → F) (i : Nat) := mul (inv (denominator r i)) (difference r i)

/-- One ordinary MLE claim if every coordinate normalizes. Otherwise use
the division-free product query in virtual. -/
theorem pull_mle (r : Nat → F) (k : Nat) (x : Vec F (hadDim k))
    (h : ∀ i < k, denominator r i ≠ zero) :
    mle r k (hadamard k x) = mul (scale (denominator r) k) (mle (point r) k x) := by
  rw [virtual]
  apply normalize _ _ _ _ _ (fun _ _ => rfl)
  intro i hi
  change mul (denominator r i) (mul (inv (denominator r i)) (difference r i)) = difference r i
  rw [← mul_assoc, mul_inv_cancel _ (h i hi), one_mul]

end Dsig.Category.HadamardQuery
