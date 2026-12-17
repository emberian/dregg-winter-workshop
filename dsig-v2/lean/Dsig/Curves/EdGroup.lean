import Dsig.Curves.Verify

/-!
# `Dsig.Curves.EdGroup` — the group law of edwards25519, as the formulas use it

Points of `-x² + y² = 1 + d x² y²` over `F = GF(2^255 - 19)` as affine pairs (`onC`), the
complete twisted-Edwards addition `add` (`a = -1`; `d` is not a square, so the denominators
`1 ± d x₁ x₂ y₁ y₂` never vanish on the curve), the identity `(0, 1)` and `neg (x, y) = (-x, y)`.
`Repr P a` says the extended projective point `P = (X : Y : Z : T)` represents `a`: `Z ≠ 0`,
`X = x Z`, `Y = y Z` and `T Z = X Y`.

`GroupLaw` is what the batch verification of Ed25519 (`Dsig.Sidecar.Ed25519Batch`) uses of the
curve's group, stated without Mathlib so that the circuits' consumers stay Mathlib-free:

* `add` is a commutative group on the curve's points (closure, associativity, identity, inverse);
* the circuits' formulas compute it: `Edwards.edAdd` (HWCD `add-2008-hwcd-3`) of representatives
  represents the sum, `Edwards.edDbl` (`dbl-2008-hwcd`) of a representative represents the double;
* every point is killed by `8 ℓ` (the group has order `8 ℓ`: `B` has order `ℓ`, a point of order
  `8` exists, and there are at most `2 p < 16 ℓ` points, two `x` for each `y`), and `B` by `ℓ`.

`DsigReal.EdGroup.groupLaw` (`dsig-v2/lean-real`) proves `GroupLaw` with Mathlib.
-/

namespace Dsig.Curves.EdGroup

open Dsig.Curves Dsig.Curves.Fp25519 Dsig.Curves.Edwards Dsig.Curves.Verify

set_option autoImplicit false

/-- An affine point `(x, y)`. -/
abbrev Aff := F × F

/-- `x^(p - 2)`: the inverse of a non-zero `x`. -/
def finv (x : F) : F := Fin.ofNat p (Nat.powMod x.val (p - 2) p)

def dF : F := Fin.ofNat p dNat

/-- `(x, y)` is on the curve. -/
def onC (a : Aff) : Prop := OnCurve a.1 a.2

def zero : Aff := (0, 1)

def neg (a : Aff) : Aff := (0 - a.1, a.2)

/-- The complete affine addition law of `-x² + y² = 1 + d x² y²`. -/
def add (a b : Aff) : Aff :=
  let t := dF * a.1 * b.1 * a.2 * b.2
  ((a.1 * b.2 + a.2 * b.1) * finv (1 + t), (a.2 * b.2 + a.1 * b.1) * finv (1 - t))

/-- `n a`, by repeated addition. -/
def nsmul : Nat → Aff → Aff
  | 0, _ => zero
  | n + 1, a => add (nsmul n a) a

/-- The extended projective point `P` represents the affine point `a`. -/
def Repr (P : Pt) (a : Aff) : Prop :=
  P.Z ≠ 0 ∧ P.X = a.1 * P.Z ∧ P.Y = a.2 * P.Z ∧ P.T * P.Z = P.X * P.Y

/-- **The group law of edwards25519 that batch verification uses.** Discharged by
`DsigReal.EdGroup.groupLaw` (`dsig-v2/lean-real`, Mathlib). -/
structure GroupLaw : Prop where
  add_on : ∀ a b, onC a → onC b → onC (add a b)
  add_assoc : ∀ a b c, onC a → onC b → onC c → add (add a b) c = add a (add b c)
  add_comm : ∀ a b, onC a → onC b → add a b = add b a
  zero_add : ∀ a, onC a → add zero a = a
  neg_add : ∀ a, onC a → add (neg a) a = zero
  add_repr : ∀ (P Q : Pt) (a b : Aff), onC a → onC b → Repr P a → Repr Q b → Repr (edAdd P Q) (add a b)
  dbl_repr : ∀ (P : Pt) (a : Aff), onC a → Repr P a → Repr (edDbl P) (add a a)
  order : ∀ a, onC a → nsmul (8 * ellNat) a = zero
  base_ell : nsmul ellNat (Fin.ofNat p bxNat, Fin.ofNat p byNat) = zero

end Dsig.Curves.EdGroup
