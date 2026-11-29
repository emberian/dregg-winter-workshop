/-
# `Dsig.Piop.TwistChar2` — the verifier's characteristic-2 formulas

The Twist model states its closed forms in a form valid in every characteristic. The Rust
computes them over a field with `1 + 1 = 0`:

| model | Rust |
|---|---|
| `eq(a, b) = ab + (1 - a)(1 - b)` | `1 + a + b` |
| `x - y` | `x + y` |
| `lt` step `(1 - a) b + eq(a, b) lt` | `(1 + a) b + (1 + a + b) lt` |
| `lane_weight`: `Π ((1 - x) + x w)` | `Π (1 + x + x w)` |
| MLE fold `lo + r (hi - lo)` | `lo + r (lo + hi)` |
| digit claim `eq(x, a~(y)) = value` | `a~(y) = value + 1 + x` |

This file defines each Rust formula as the Rust writes it (left folds from `ONE` or `ZERO` over
the zipped slices) and proves it equal to the model's form when `add one one = zero`.
-/
import Dsig.Piop.TwistMleAlgebra

namespace Dsig.Piop.Twist

set_option autoImplicit false

open CommRingOps LawfulCommRing

section Char2

variable {R : Type} [LawfulCommRing R]

/-- The ring has characteristic 2. -/
abbrev Char2 (R : Type) [LawfulCommRing R] : Prop := add (one : R) one = zero

variable (h2 : Char2 R)
include h2

theorem add_self_char2 (a : R) : add a a = zero := by
  have h : add a a = mul (add one one) a := by rw [right_distrib, one_mul]
  rw [h, h2, zero_mul]

theorem neg_char2 (a : R) : neg a = a :=
  calc neg a = add (neg a) (add a a) := by rw [add_self_char2 h2, add_zero]
    _ = a := by rw [← add_assoc, add_left_neg, zero_add]

/-- `x - y = x + y`. -/
theorem sub_char2 (a b : R) : sub a b = add a b := by rw [sub_eq_add_neg, neg_char2 h2]

theorem add_cancel_left_char2 (a b : R) : add a (add a b) = b := by
  rw [← add_assoc, add_self_char2 h2, zero_add]

/-- `eq(a, b) = 1 + a + b`. -/
theorem eqBit_char2 (a b : R) : eqBit a b = add (add one a) b := by
  unfold eqBit
  rw [sub_char2 h2, sub_char2 h2, right_distrib, one_mul, left_distrib, mul_one]
  -- ab + ((1 + b) + (a + ab)) = (1 + a) + b
  rw [add_comm (add one b) (add a (mul a b)), ← add_assoc, add_comm a (mul a b),
    add_cancel_left_char2 h2, ← add_assoc, add_comm a one]

/-- `eq(x, c) = v  ↔  c = v + 1 + x`: the digit claim as `assemble_claims` states it. -/
theorem eqBit_claim_char2 (x c v : R) : eqBit x c = v ↔ c = add (add v one) x := by
  rw [eqBit_char2 h2, add_assoc v]
  constructor
  · intro h
    rw [← h, add_comm (add (add one x) c), add_cancel_left_char2 h2]
  · intro h
    rw [h, add_comm v, add_cancel_left_char2 h2]

/-- One step of the Rust `lt_points` fold. -/
theorem ltStep_char2 (lt a b : R) :
    ltStep lt a b = add (mul (add one a) b) (mul (add (add one a) b) lt) := by
  unfold ltStep
  rw [sub_char2 h2, eqBit_char2 h2]

end Char2

/-! ## Rust-shaped formulas -/

section Rust

variable {R : Type} [LawfulCommRing R]

/-- `eq_points`: `a.iter().zip(b).fold(ONE, |acc, (x, y)| acc * (ONE + x + y))`. -/
def eqPointsRs (a b : List R) : R :=
  (a.zip b).foldl (fun acc p => mul acc (add (add one p.1) p.2)) one

/-- `lt_points`: `x.iter().zip(y).fold(ZERO, |lt, (a, b)| (ONE + a) * b + (ONE + a + b) * lt)`. -/
def ltPointsRs (x y : List R) : R :=
  (x.zip y).foldl (fun lt p => add (mul (add one p.1) p.2) (mul (add (add one p.1) p.2) lt)) zero

/-- `lane_weight`: `point.iter().enumerate().fold(ONE, |acc, (i, x)| acc * (ONE + x + x w_i))`,
with the lane weights `w_i` as a list. -/
def laneWeightRs (ws xs : List R) : R :=
  (xs.zip ws).foldl (fun acc p => mul acc (add (add one p.1) (mul p.1 p.2))) one

/-- `product`: `xs.iter().fold(ONE, |a, &x| a * x)` over `xs[0..n]`. -/
def productRs (f : Nat → R) (n : Nat) : R :=
  ((List.range n).map f).foldl mul one

/-- The binary-field fold: `lo + r (lo + hi)`. -/
def foldLowRs (v : Nat → R) (r : R) : Nat → R :=
  fun j => add (v (2 * j)) (mul r (add (v (2 * j)) (v (2 * j + 1))))

def foldAllRs (v : Nat → R) : List R → Nat → R
  | [] => v
  | r :: rs => foldAllRs (foldLowRs v r) rs

/-- `mle_eval`: fold the low variable first, then read entry 0. -/
def mleRs (v : Nat → R) (rs : List R) : R := foldAllRs v rs 0

theorem productRs_eq (f : Nat → R) : ∀ n, productRs f n = prodTo f n
  | 0 => rfl
  | n + 1 => by
    unfold productRs
    rw [List.range_succ, List.map_append, List.foldl_append]
    show mul (((List.range n).map f).foldl mul one) (f n) = mul (prodTo f n) (f n)
    rw [← productRs_eq f n]
    rfl

variable (h2 : Char2 R)
include h2

theorem eqPointsRs_acc : ∀ (acc : R) (a b : List R),
    (a.zip b).foldl (fun acc p => mul acc (add (add one p.1) p.2)) acc = mul acc (eqPoints a b)
  | acc, [], [] => (mul_one acc).symm
  | acc, [], _ :: _ => (mul_one acc).symm
  | acc, _ :: _, [] => (mul_one acc).symm
  | acc, x :: a, y :: b => by
    rw [List.zip_cons_cons, List.foldl_cons, eqPointsRs_acc _ a b, eqPoints, eqBit_char2 h2,
      mul_assoc]

theorem eqPointsRs_eq (a b : List R) : eqPointsRs a b = eqPoints a b := by
  rw [eqPointsRs, eqPointsRs_acc h2, one_mul]

theorem ltPointsRs_acc : ∀ (lt : R) (x y : List R),
    (x.zip y).foldl (fun lt p => add (mul (add one p.1) p.2) (mul (add (add one p.1) p.2) lt)) lt
      = ltAcc lt x y
  | lt, [], [] => rfl
  | lt, [], _ :: _ => rfl
  | lt, _ :: _, [] => rfl
  | lt, a :: x, b :: y => by
    rw [List.zip_cons_cons, List.foldl_cons, ltPointsRs_acc _ x y, ltAcc, ltStep_char2 h2]

theorem ltPointsRs_eq (x y : List R) : ltPointsRs x y = ltPoints x y := by
  rw [ltPointsRs, ltPointsRs_acc h2]
  rfl

theorem laneWeightRs_acc : ∀ (acc : R) (ws xs : List R),
    (xs.zip ws).foldl (fun acc p => mul acc (add (add one p.1) (mul p.1 p.2))) acc
      = mul acc (laneWeight ws xs)
  | acc, [], [] => (mul_one acc).symm
  | acc, _ :: _, [] => (mul_one acc).symm
  | acc, [], _ :: _ => (mul_one acc).symm
  | acc, w :: ws, x :: xs => by
    rw [List.zip_cons_cons, List.foldl_cons, laneWeightRs_acc _ ws xs, laneWeight, sub_char2 h2,
      mul_assoc]

theorem laneWeightRs_eq (ws xs : List R) : laneWeightRs ws xs = laneWeight ws xs := by
  rw [laneWeightRs, laneWeightRs_acc h2, one_mul]

theorem foldLowRs_eq (v : Nat → R) (r : R) : foldLowRs v r = foldLow v r := by
  funext j
  unfold foldLowRs foldLow
  rw [sub_char2 h2, add_comm (v (2 * j + 1))]

theorem foldAllRs_eq : ∀ (rs : List R) (v : Nat → R), foldAllRs v rs = foldAll v rs
  | [], _ => rfl
  | r :: rs, v => by
    rw [foldAllRs, foldAll, foldLowRs_eq h2]
    exact foldAllRs_eq rs _

/-- `mle_eval` (binary-field fold) is the model's extension `mle`. -/
theorem mleRs_eq (v : Nat → R) (rs : List R) : mleRs v rs = mle v rs := by
  rw [mleRs, mle, foldAllRs_eq h2]

end Rust

end Dsig.Piop.Twist
