import Coordination.Denominations

/-! Ordered demands and finite routing laws. Multiplicity represents probability. -/
namespace Coordination.Denominations.Minimax

structure Law (ds : List Nat) (r N : Nat) where
  choices : List Nat → List (List Nat)
  size : ∀ x : List Nat, x.length = r → x.sum = ds.sum → (choices x).length = N
  valid : ∀ x : List Nat, x.length = r → x.sum = ds.sum → ∀ i ∈ choices x, Route ds x i

def Budget {ds : List Nat} {r N : Nat} (p : Law ds r N) (δ : Nat) : Prop :=
  ∀ x y : List Nat, x.length = r → x.sum = ds.sum → y.length = r → y.sum = ds.sum →
    ∀ j : Nat, j < r → x[j]?.getD 0 = y[j]?.getD 0 →
      Counts.count j (p.choices x) ≤ Counts.count j (p.choices y) + δ

/-- Targets in units of 1/D of a two. The width w uses the same scale. -/
structure Targets (B r d D w : Nat) where
  fill : List Nat → List Nat
  length : ∀ x : List Nat, x.length = r → x.sum = B → (fill x).length = r
  total : ∀ x : List Nat, x.length = r → x.sum = B → (fill x).sum = D*d
  cap : ∀ x : List Nat, x.length = r → x.sum = B → ∀ j : Nat, j < r →
    (fill x)[j]?.getD 0 ≤ D * (x[j]?.getD 0 / 2)
  width : ∀ x y : List Nat, x.length = r → x.sum = B → y.length = r → y.sum = B →
    ∀ j : Nat, j < r → x[j]?.getD 0 = y[j]?.getD 0 →
      (fill x)[j]?.getD 0 ≤ (fill y)[j]?.getD 0 + w

end Coordination.Denominations.Minimax
