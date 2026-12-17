import Dsig.Bls12381.Frobenius
import Dsig.Bls12381.Curve

/-!
# `Dsig.Bls12381.SmulChain` — scalar multiplication as a chain of witnessed group-law steps

A circuit computes `[k] P` as a chain of affine points, each step a doubling or an addition with
a committed slope and a committed inverse of the slope's denominator. This module states, over
any field with an inverse (`InvLaw`), what such a chain is in the specification's terms
(`Dsig.Bls12381.Curve`):

* `smul_eq_foldl`: for `k ≥ 1`, `Pt.smul k P` is the left fold, from `P`, of
  `dblAdd P Q b = (let D := Q + Q; if b then D + P else D)` over the bits of `k` below the top
  one, most significant first (`msbBits k k.log2`);
* `tangent_eq`: a slope `l` with `l (y + y) = 3 x²` and an inverse witness `(y + y) i = 1` give
  `aff x y + aff x y = aff x3 y3` for `x3 = l² - 2 x`, `y3 = l (x - x3) - y`;
* `chord_eq`: `l (x2 - x1) = y2 - y1` with `(x2 - x1) i = 1` give the chord sum;
* `cancel_eq`: `x1 = x2` and `y1 + y2 = 0` give the identity;
* `tangent_eq_of_ne`: the tangent step when `y + y ≠ 0` is known otherwise (on `E1` it follows
  from the curve equation, so a circuit needs no inverse witness for a doubling);
* `tangent_onCurve`, `chord_onCurve`: both steps keep a point on `y² = x³ + b`.

The inverse witness is what makes each step the specification's step: it shows the
denominator is not zero, so `Pt.add` takes the branch whose slope the circuit committed, and
`InvLaw` makes that slope unique.
-/

namespace Dsig.Bls12381

open Lean.Grind

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-- What the affine group law needs of a field: `0 ≠ 1`, and `FieldInv.inv` inverts every
nonzero element. -/
structure InvLaw (F : Type) [CommRing F] [FieldInv F] : Prop where
  zero_ne_one : (0 : F) ≠ 1
  mul_inv : ∀ a : F, a ≠ 0 → a * FieldInv.inv a = 1

/-- `Fp` is such a field (`Fp.mul_inv`). -/
theorem Fp.invLaw : InvLaw Fp := ⟨by decide, fun _ h => Fp.mul_inv h⟩

/-- `r` has 255 bits: double-and-add for `[r] P` takes 254 steps below the top bit. -/
theorem r_log2 : r.log2 = 254 := (Nat.log2_eq_iff (by decide)).2 ⟨by decide, by decide⟩

namespace Pt

variable {F : Type} [CommRing F] [DecidableEq F] [FieldInv F]

/-! ## Double-and-add as a fold -/

/-- The bits of `k` at positions `n - 1, …, 0`, most significant first. -/
def msbBits (k n : Nat) : List Bool := (List.range n).map fun j => k.testBit (n - 1 - j)

/-- One step of double-and-add: double `Q`, then add `P` when the bit is set. -/
def dblAdd (P Q : Pt F) (b : Bool) : Pt F := let D := add Q Q; if b then add D P else D

theorem msbBits_length (k n : Nat) : (msbBits k n).length = n := by simp [msbBits]

theorem msbBits_succ (k n : Nat) : msbBits k (n + 1) = msbBits (k / 2) n ++ [decide (k % 2 = 1)] := by
  simp only [msbBits, List.range_succ, List.map_append, List.map_singleton]
  congr 1
  · apply List.map_congr_left
    intro j hj
    rw [List.mem_range] at hj
    rw [Nat.testBit_div_two]
    congr 1
    omega
  · rw [show n + 1 - 1 - n = 0 by omega, Nat.testBit_zero]

theorem msbBits_cons (k n : Nat) : msbBits k (n + 1) = k.testBit n :: msbBits k n := by
  simp only [msbBits, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  apply List.map_congr_left
  intro j _
  simp only [Function.comp, Nat.succ_eq_add_one]
  congr 1
  omega

/-- `smulBits` is the fold of `dblAdd` over the `n` low bits of `k`, most significant first,
from the identity. -/
theorem smulBits_eq (P : Pt F) : ∀ (n k : Nat), smulBits P k n = (msbBits k n).foldl (dblAdd P) inf
  | 0, _ => rfl
  | n + 1, k => by
    rw [msbBits_succ, List.foldl_append, ← smulBits_eq P n (k / 2)]
    simp only [smulBits, List.foldl_cons, List.foldl_nil, dblAdd, decide_eq_true_eq]

/-- **Double-and-add from the top bit.** For `k ≥ 1`, `[k] P` is the fold of `dblAdd P`, from
`P`, over the bits of `k` below its top bit, most significant first. -/
theorem smul_eq_foldl (P : Pt F) {k : Nat} (hk : 1 ≤ k) :
    smul k P = (msbBits k k.log2).foldl (dblAdd P) P := by
  rw [smul, smulBits_eq, msbBits_cons, List.foldl_cons, Nat.testBit_log2 (by omega)]
  rfl

/-- **A double-and-add chain.** If `Q 0 = P` and, for each `j < k.log2`, `Q (j + 1)` is one
double-and-add step from `Q j` at bit `k.log2 - 1 - j` of `k`, then `[k] P = Q k.log2`. A circuit
holds `Q j` in committed slots and discharges each step with `tangent_eq`, `chord_eq` or
`cancel_eq`. -/
theorem smul_of_steps (P : Pt F) {k : Nat} (hk : 1 ≤ k) (Q : Nat → Pt F) (h0 : Q 0 = P)
    (hs : ∀ j, j < k.log2 → Q (j + 1) = dblAdd P (Q j) (k.testBit (k.log2 - 1 - j))) :
    smul k P = Q k.log2 := by
  rw [smul_eq_foldl P hk]
  have pre : ∀ m, m ≤ k.log2 →
      ((List.range m).map fun j => k.testBit (k.log2 - 1 - j)).foldl (dblAdd P) P = Q m := by
    intro m
    induction m with
    | zero => intro _; simp [h0]
    | succ m ih =>
      intro hm
      rw [List.range_succ, List.map_append, List.foldl_append, ih (by omega), hs m (by omega)]
      rfl
  exact pre _ (Nat.le_refl _)

/-! ## Witnessed steps -/

theorem ne_zero_of_mul_eq_one (hF : InvLaw F) {a i : F} (h : a * i = 1) : a ≠ 0 := by
  intro ha
  apply hF.zero_ne_one
  rw [← h, ha]
  grind

/-- A slope fixed by `l * d = n` with `d ≠ 0` is `n * d⁻¹`. -/
theorem slope_eq (hF : InvLaw F) {l d n : F} (hd : d ≠ 0) (h : l * d = n) :
    n * FieldInv.inv d = l := by
  have hi := hF.mul_inv d hd
  rw [← h]
  grind

/-- **Tangent at a point with `y + y ≠ 0`.** A slope `l` with `l (y + y) = 3 x²` and
`x3 = l² - 2 x`, `y3 = l (x - x3) - y` give `aff x y + aff x y = aff x3 y3`. -/
theorem tangent_eq_of_ne (hF : InvLaw F) {x y l x3 y3 : F} (h2 : y + y ≠ 0)
    (hl : l * (y + y) = 3 * (x * x)) (hx : x3 = l * l - x - x) (hy : y3 = l * (x - x3) - y) :
    add (aff x y) (aff x y) = aff x3 y3 := by
  have h2' : 2 * y ≠ 0 := fun h => h2 (by grind)
  have hs := slope_eq hF h2' (show l * (2 * y) = 3 * (x * x) by grind)
  simp only [add, h2, ↓reduceIte, hs]
  congr 1 <;> grind

/-- **Tangent.** A slope `l` with `l (y + y) = 3 x²`, an inverse witness `(y + y) i = 1`, and
`x3 = l² - 2 x`, `y3 = l (x - x3) - y` give `aff x y + aff x y = aff x3 y3`. -/
theorem tangent_eq (hF : InvLaw F) {x y l i x3 y3 : F} (hi : (y + y) * i = 1)
    (hl : l * (y + y) = 3 * (x * x)) (hx : x3 = l * l - x - x) (hy : y3 = l * (x - x3) - y) :
    add (aff x y) (aff x y) = aff x3 y3 :=
  tangent_eq_of_ne hF (ne_zero_of_mul_eq_one hF hi) hl hx hy

/-- **Chord.** A slope `l` with `l (x2 - x1) = y2 - y1`, an inverse witness `(x2 - x1) i = 1`,
and `x3 = l² - x1 - x2`, `y3 = l (x1 - x3) - y1` give `aff x1 y1 + aff x2 y2 = aff x3 y3`. -/
theorem chord_eq (hF : InvLaw F) {x1 y1 x2 y2 l i x3 y3 : F} (hi : (x2 - x1) * i = 1)
    (hl : l * (x2 - x1) = y2 - y1) (hx : x3 = l * l - x1 - x2) (hy : y3 = l * (x1 - x3) - y1) :
    add (aff x1 y1) (aff x2 y2) = aff x3 y3 := by
  have hd : x2 - x1 ≠ 0 := ne_zero_of_mul_eq_one hF hi
  have hne : x1 ≠ x2 := fun h => hd (by rw [h]; grind)
  have hs := slope_eq hF hd hl
  simp only [add, hne, ↓reduceIte, hs]
  congr 1 <;> grind

/-- **Opposite points.** `x1 = x2` and `y1 + y2 = 0` give `aff x1 y1 + aff x2 y2 = O`. -/
theorem cancel_eq {x1 y1 x2 y2 : F} (hx : x1 = x2) (hy : y1 + y2 = 0) :
    add (aff x1 y1) (aff x2 y2) = inf := by
  simp only [add, hx, hy, ↓reduceIte]

/-- **The tangent step stays on the curve.** On `y² = x³ + b`, a slope `l` with
`l (y + y) = 3 x²` gives a point `x3 = l² - 2 x`, `y3 = l (x - x3) - y` of the curve: the
tangent line meets the curve twice at `x`, and `y3² - x3³ - b` is
`(l (y + y) - 3 x²) (x3 - x) + (y² - x³ - b)`. -/
theorem tangent_onCurve {b x y l x3 y3 : F} (h : OnCurve b (aff x y))
    (hl : l * (y + y) = 3 * (x * x)) (hx : x3 = l * l - x - x) (hy : y3 = l * (x - x3) - y) :
    OnCurve b (aff x3 y3) := by
  simp only [OnCurve] at h ⊢
  have e : y3 * y3 - (x3 * x3 * x3 + b) =
      (l * (y + y) - 3 * (x * x)) * (x3 - x) + (y * y - (x * x * x + b)) := by
    subst hx hy; grind
  rw [hl, h] at e
  grind

/-- **The chord step stays on the curve.** On `y² = x³ + b`, two points with `x1 ≠ x2` (an
inverse witness `(x2 - x1) i = 1`) and a slope `l` with `l (x2 - x1) = y2 - y1` give a point
`x3 = l² - x1 - x2`, `y3 = l (x1 - x3) - y1` of the curve: `(Y - y1 - l (X - x1))` cuts the
cubic in `x1, x2, x3`, so `(l (X - x1) + y1)² - X³ - b + (X - x1) (X - x2) (X - x3)` is affine
in `X`, and its value at `x3` is interpolated from those at `x1` and `x2`. -/
theorem chord_onCurve {b x1 y1 x2 y2 l i x3 y3 : F} (h1 : OnCurve b (aff x1 y1))
    (h2 : OnCurve b (aff x2 y2)) (hi : (x2 - x1) * i = 1) (hl : l * (x2 - x1) = y2 - y1)
    (hx : x3 = l * l - x1 - x2) (hy : y3 = l * (x1 - x3) - y1) : OnCurve b (aff x3 y3) := by
  simp only [OnCurve] at h1 h2 ⊢
  have e : (x2 - x1) * (y3 * y3 - (x3 * x3 * x3 + b)) =
      (x2 - x3) * (y1 * y1 - (x1 * x1 * x1 + b)) +
        (x3 - x1) * ((l * (x2 - x1) + y1) * (l * (x2 - x1) + y1) - (x2 * x2 * x2 + b)) := by
    subst hx hy; grind
  rw [hl, h1, show y2 - y1 + y1 = y2 by grind, h2] at e
  have e' : (x2 - x1) * (y3 * y3 - (x3 * x3 * x3 + b)) = 0 := by rw [e]; grind
  have hz : y3 * y3 - (x3 * x3 * x3 + b) = 0 := by
    calc y3 * y3 - (x3 * x3 * x3 + b) = ((x2 - x1) * i) * (y3 * y3 - (x3 * x3 * x3 + b)) := by
          rw [hi]; grind
      _ = i * ((x2 - x1) * (y3 * y3 - (x3 * x3 * x3 + b))) := by grind
      _ = 0 := by rw [e']; grind
  clear e e' h1 h2 hl hi hx hy
  grind

theorem inf_add (Q : Pt F) : add inf Q = Q := rfl

end Pt

end Dsig.Bls12381
