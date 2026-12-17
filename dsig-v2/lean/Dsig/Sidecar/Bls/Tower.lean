import Dsig.Sidecar.Expr
import Dsig.Bls12381.Frobenius

/-!
# `Dsig.Sidecar.Bls.Tower` — `Fp2`, `Fp6`, `Fp12` arithmetic over field expressions

The BLS12-381 circuits over `Fin p` (`p` BLS12-381's base-field modulus) state their checks as
residuals (`Dsig.Sidecar.Expr`). An element of the tower is held symbolically: `X2` is two
expressions (`c0 + c1 u`), `X6` three `X2` (`c0 + c1 v + c2 v²`) and `X12` two `X6`
(`c0 + c1 w`), in the coordinates of `Dsig.Bls12381.Field` (`u² = -1`, `v³ = ξ = u + 1`,
`w² = v`). The operations are the schoolbook formulas; every quadratic form they produce is one
sum of products of slots, which is what a zero check over committed slots costs.

Evaluation (`X2.ev`, `X6.ev`, `X12.ev`) is a ring homomorphism into the specification's
`Fp2`, `Fp6`, `Fp12` (`ev_add`, `ev_mul`, …), so a residual built from these operations
evaluates to the specification's arithmetic by rewriting. `X12.frob` is the `p`-power Frobenius
with constant multipliers (`gam1`, `del1` of `Dsig.Bls12381.Frobenius`), and
`X12.ev_frob : ev (frob x) = ev x ^ p`.

Slot layouts: `X2.slot s` is slots `s, s + 1`; `X6.slot s` six slots `c0.c0, c0.c1, c1.c0, …`;
`X12.slot s` twelve, `c0` first.
-/

namespace Dsig.Sidecar.Bls

open Dsig.Bls12381 Dsig.Sidecar Lean.Grind

set_option autoImplicit false

/-- Slot values over BLS12-381's base field. -/
abbrev Val := Nat → Fp

/-- A literal field element. -/
def lit (a : Fp) : Ex := .const a.val

@[simp] theorem ev_lit (V : Val) (a : Fp) : Ex.ev V (lit a) = a := Fin.ofNat_val_eq_self a

/-! ## `Fp2` -/

structure X2 where
  c0 : Ex
  c1 : Ex
  deriving Repr, Inhabited

namespace X2

def ev (V : Val) (x : X2) : Fp2 := ⟨Ex.ev V x.c0, Ex.ev V x.c1⟩

instance : Add X2 := ⟨fun a b => ⟨a.c0 + b.c0, a.c1 + b.c1⟩⟩
instance : Sub X2 := ⟨fun a b => ⟨a.c0 - b.c0, a.c1 - b.c1⟩⟩
instance : Neg X2 := ⟨fun a => ⟨-a.c0, -a.c1⟩⟩
/-- `(a0 + a1 u)(b0 + b1 u) = (a0 b0 - a1 b1) + (a0 b1 + a1 b0) u`. -/
instance : Mul X2 := ⟨fun a b => ⟨a.c0 * b.c0 - a.c1 * b.c1, a.c0 * b.c1 + a.c1 * b.c0⟩⟩

def zero : X2 := ⟨0, 0⟩
def one : X2 := ⟨1, 0⟩
/-- An element of `Fp` inside `Fp2`. -/
def ofEx (e : Ex) : X2 := ⟨e, 0⟩
/-- A literal of `Fp2`. -/
def lit (a : Fp2) : X2 := ⟨Bls.lit a.c0, Bls.lit a.c1⟩
/-- Slots `s, s + 1`. -/
def slot (s : Nat) : X2 := ⟨.var s, .var (s + 1)⟩
/-- `x * ξ = x (1 + u)`. -/
def mulXi (a : X2) : X2 := ⟨a.c0 - a.c1, a.c0 + a.c1⟩
def conj (a : X2) : X2 := ⟨a.c0, -a.c1⟩
/-- `e * x` for `e` in `Fp`. -/
def scale (e : Ex) (a : X2) : X2 := ⟨e * a.c0, e * a.c1⟩
/-- The residuals of `x = 0`. -/
def zeros (a : X2) : List Ex := [a.c0, a.c1]

variable (V : Val)

@[simp] theorem add_c0 (a b : X2) : (a + b).c0 = a.c0 + b.c0 := rfl
@[simp] theorem add_c1 (a b : X2) : (a + b).c1 = a.c1 + b.c1 := rfl
@[simp] theorem sub_c0 (a b : X2) : (a - b).c0 = a.c0 - b.c0 := rfl
@[simp] theorem sub_c1 (a b : X2) : (a - b).c1 = a.c1 - b.c1 := rfl
@[simp] theorem neg_c0 (a : X2) : (-a).c0 = -a.c0 := rfl
@[simp] theorem neg_c1 (a : X2) : (-a).c1 = -a.c1 := rfl
@[simp] theorem mul_c0 (a b : X2) : (a * b).c0 = a.c0 * b.c0 - a.c1 * b.c1 := rfl
@[simp] theorem mul_c1 (a b : X2) : (a * b).c1 = a.c0 * b.c1 + a.c1 * b.c0 := rfl
@[simp] theorem ev_c0 (a : X2) : (ev V a).c0 = Ex.ev V a.c0 := rfl
@[simp] theorem ev_c1 (a : X2) : (ev V a).c1 = Ex.ev V a.c1 := rfl

@[simp] theorem ev_add (a b : X2) : ev V (a + b) = ev V a + ev V b := by
  apply Quad.ext <;> simp
@[simp] theorem ev_sub (a b : X2) : ev V (a - b) = ev V a - ev V b := by
  apply Quad.ext <;> simp
@[simp] theorem ev_neg (a : X2) : ev V (-a) = -ev V a := by
  apply Quad.ext <;> simp
@[simp] theorem ev_mul (a b : X2) : ev V (a * b) = ev V a * ev V b := by
  apply Quad.ext <;> simp <;> grind
@[simp] theorem ev_zero : ev V zero = 0 := by
  apply Quad.ext <;> simp [zero]
@[simp] theorem ev_one : ev V one = 1 := by
  apply Quad.ext <;> simp [one]
@[simp] theorem ev_ofEx (e : Ex) : ev V (ofEx e) = Quad.ι (Ex.ev V e) := by
  apply Quad.ext <;> simp [ofEx]
@[simp] theorem ev_lit (a : Fp2) : ev V (lit a) = a := by apply Quad.ext <;> simp [lit]
@[simp] theorem ev_slot (s : Nat) : ev V (slot s) = ⟨V s, V (s + 1)⟩ := rfl
@[simp] theorem ev_mulXi (a : X2) : ev V (mulXi a) = ξ * ev V a := by
  apply Quad.ext <;> simp [mulXi, ξ] <;> grind
@[simp] theorem ev_conj (a : X2) : ev V (conj a) = Quad.conj (ev V a) := by
  apply Quad.ext <;> simp [conj]
@[simp] theorem ev_scale (e : Ex) (a : X2) : ev V (scale e a) = Quad.ι (Ex.ev V e) * ev V a := by
  apply Quad.ext <;> simp [scale] <;> grind

theorem eq_zero_of_zeros {a : X2} (h : ∀ e ∈ zeros a, Ex.ev V e = 0) : ev V a = 0 := by
  apply Quad.ext
  · exact h _ (by simp [zeros])
  · exact h _ (by simp [zeros])

end X2

/-! ## `Fp6` -/

structure X6 where
  c0 : X2
  c1 : X2
  c2 : X2
  deriving Repr, Inhabited

namespace X6

def ev (V : Val) (x : X6) : Fp6 := ⟨X2.ev V x.c0, X2.ev V x.c1, X2.ev V x.c2⟩

instance : Add X6 := ⟨fun a b => ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2⟩⟩
instance : Sub X6 := ⟨fun a b => ⟨a.c0 - b.c0, a.c1 - b.c1, a.c2 - b.c2⟩⟩
instance : Neg X6 := ⟨fun a => ⟨-a.c0, -a.c1, -a.c2⟩⟩
/-- The schoolbook product in `Fp2[v]/(v³ - ξ)`. -/
instance : Mul X6 := ⟨fun a b =>
  ⟨a.c0 * b.c0 + X2.mulXi (a.c1 * b.c2 + a.c2 * b.c1),
   a.c0 * b.c1 + a.c1 * b.c0 + X2.mulXi (a.c2 * b.c2),
   a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0⟩⟩

def zero : X6 := ⟨X2.zero, X2.zero, X2.zero⟩
def one : X6 := ⟨X2.one, X2.zero, X2.zero⟩
def ofX2 (a : X2) : X6 := ⟨a, X2.zero, X2.zero⟩
def lit (a : Fp6) : X6 := ⟨X2.lit a.c0, X2.lit a.c1, X2.lit a.c2⟩
/-- Six slots from `s`. -/
def slot (s : Nat) : X6 := ⟨X2.slot s, X2.slot (s + 2), X2.slot (s + 4)⟩
/-- `x * v`: `(c0, c1, c2) ↦ (ξ c2, c0, c1)`. -/
def mulV (a : X6) : X6 := ⟨X2.mulXi a.c2, a.c0, a.c1⟩
def zeros (a : X6) : List Ex := a.c0.zeros ++ a.c1.zeros ++ a.c2.zeros

variable (V : Val)

@[simp] theorem add_c0 (a b : X6) : (a + b).c0 = a.c0 + b.c0 := rfl
@[simp] theorem add_c1 (a b : X6) : (a + b).c1 = a.c1 + b.c1 := rfl
@[simp] theorem add_c2 (a b : X6) : (a + b).c2 = a.c2 + b.c2 := rfl
@[simp] theorem sub_c0 (a b : X6) : (a - b).c0 = a.c0 - b.c0 := rfl
@[simp] theorem sub_c1 (a b : X6) : (a - b).c1 = a.c1 - b.c1 := rfl
@[simp] theorem sub_c2 (a b : X6) : (a - b).c2 = a.c2 - b.c2 := rfl
@[simp] theorem neg_c0 (a : X6) : (-a).c0 = -a.c0 := rfl
@[simp] theorem neg_c1 (a : X6) : (-a).c1 = -a.c1 := rfl
@[simp] theorem neg_c2 (a : X6) : (-a).c2 = -a.c2 := rfl
@[simp] theorem mul_c0 (a b : X6) : (a * b).c0 = a.c0 * b.c0 + X2.mulXi (a.c1 * b.c2 + a.c2 * b.c1) := rfl
@[simp] theorem mul_c1 (a b : X6) : (a * b).c1 = a.c0 * b.c1 + a.c1 * b.c0 + X2.mulXi (a.c2 * b.c2) := rfl
@[simp] theorem mul_c2 (a b : X6) : (a * b).c2 = a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0 := rfl
@[simp] theorem ev_c0 (a : X6) : (ev V a).c0 = X2.ev V a.c0 := rfl
@[simp] theorem ev_c1 (a : X6) : (ev V a).c1 = X2.ev V a.c1 := rfl
@[simp] theorem ev_c2 (a : X6) : (ev V a).c2 = X2.ev V a.c2 := rfl

@[simp] theorem ev_add (a b : X6) : ev V (a + b) = ev V a + ev V b := by
  apply Cubic.ext <;> simp
@[simp] theorem ev_sub (a b : X6) : ev V (a - b) = ev V a - ev V b := by
  apply Cubic.ext <;> simp
@[simp] theorem ev_neg (a : X6) : ev V (-a) = -ev V a := by
  apply Cubic.ext <;> simp
@[simp] theorem ev_mul (a b : X6) : ev V (a * b) = ev V a * ev V b := by
  apply Cubic.ext <;> simp only [mul_c0, mul_c1, mul_c2, X2.ev_add, X2.ev_mul, X2.ev_mulXi,
    Cubic.mul_c0, Cubic.mul_c1, Cubic.mul_c2, ev_c0, ev_c1, ev_c2]
@[simp] theorem ev_zero : ev V zero = 0 := by apply Cubic.ext <;> simp [zero]
@[simp] theorem ev_one : ev V one = 1 := by apply Cubic.ext <;> simp [one]
@[simp] theorem ev_ofX2 (a : X2) : ev V (ofX2 a) = Cubic.ι (X2.ev V a) := by
  apply Cubic.ext <;> simp [ofX2]
@[simp] theorem ev_lit (a : Fp6) : ev V (lit a) = a := by apply Cubic.ext <;> simp [lit]
@[simp] theorem ev_mulV (a : X6) : ev V (mulV a) = vv * ev V a := by
  apply Cubic.ext <;> simp [mulV, vv, Cubic.gen] <;> grind

theorem eq_zero_of_zeros {a : X6} (h : ∀ e ∈ zeros a, Ex.ev V e = 0) : ev V a = 0 := by
  apply Cubic.ext
  · exact X2.eq_zero_of_zeros V fun e he => h e (by simp [zeros, he])
  · exact X2.eq_zero_of_zeros V fun e he => h e (by simp [zeros, he])
  · exact X2.eq_zero_of_zeros V fun e he => h e (by simp [zeros, he])

end X6

/-! ## `Fp12` -/

structure X12 where
  c0 : X6
  c1 : X6
  deriving Repr, Inhabited

namespace X12

def ev (V : Val) (x : X12) : Fp12 := ⟨X6.ev V x.c0, X6.ev V x.c1⟩

instance : Add X12 := ⟨fun a b => ⟨a.c0 + b.c0, a.c1 + b.c1⟩⟩
instance : Sub X12 := ⟨fun a b => ⟨a.c0 - b.c0, a.c1 - b.c1⟩⟩
/-- The schoolbook product in `Fp6[w]/(w² - v)`. -/
instance : Mul X12 := ⟨fun a b => ⟨a.c0 * b.c0 + X6.mulV (a.c1 * b.c1), a.c0 * b.c1 + a.c1 * b.c0⟩⟩

def one : X12 := ⟨X6.one, X6.zero⟩
def ofX6 (a : X6) : X12 := ⟨a, X6.zero⟩
def lit (a : Fp12) : X12 := ⟨X6.lit a.c0, X6.lit a.c1⟩
/-- Twelve slots from `s`. -/
def slot (s : Nat) : X12 := ⟨X6.slot s, X6.slot (s + 6)⟩
def conj (a : X12) : X12 := ⟨a.c0, -a.c1⟩
def zeros (a : X12) : List Ex := a.c0.zeros ++ a.c1.zeros

variable (V : Val)

@[simp] theorem add_c0 (a b : X12) : (a + b).c0 = a.c0 + b.c0 := rfl
@[simp] theorem add_c1 (a b : X12) : (a + b).c1 = a.c1 + b.c1 := rfl
@[simp] theorem sub_c0 (a b : X12) : (a - b).c0 = a.c0 - b.c0 := rfl
@[simp] theorem sub_c1 (a b : X12) : (a - b).c1 = a.c1 - b.c1 := rfl
@[simp] theorem mul_c0 (a b : X12) : (a * b).c0 = a.c0 * b.c0 + X6.mulV (a.c1 * b.c1) := rfl
@[simp] theorem mul_c1 (a b : X12) : (a * b).c1 = a.c0 * b.c1 + a.c1 * b.c0 := rfl
@[simp] theorem ev_c0 (a : X12) : (ev V a).c0 = X6.ev V a.c0 := rfl
@[simp] theorem ev_c1 (a : X12) : (ev V a).c1 = X6.ev V a.c1 := rfl

@[simp] theorem ev_add (a b : X12) : ev V (a + b) = ev V a + ev V b := by
  apply Quad.ext <;> simp
@[simp] theorem ev_sub (a b : X12) : ev V (a - b) = ev V a - ev V b := by
  apply Quad.ext <;> simp
@[simp] theorem ev_mul (a b : X12) : ev V (a * b) = ev V a * ev V b := by
  apply Quad.ext <;> simp only [mul_c0, mul_c1, X6.ev_add, X6.ev_mul, X6.ev_mulV,
    Quad.mul_c0, Quad.mul_c1, ev_c0, ev_c1]
@[simp] theorem ev_one : ev V one = 1 := by apply Quad.ext <;> simp [one]
@[simp] theorem ev_ofX6 (a : X6) : ev V (ofX6 a) = Quad.ι (X6.ev V a) := by
  apply Quad.ext <;> simp [ofX6]
@[simp] theorem ev_lit (a : Fp12) : ev V (lit a) = a := by apply Quad.ext <;> simp [lit]
@[simp] theorem ev_conj (a : X12) : ev V (conj a) = Quad.conj (ev V a) := by
  apply Quad.ext <;> simp [conj]

theorem eq_zero_of_zeros {a : X12} (h : ∀ e ∈ zeros a, Ex.ev V e = 0) : ev V a = 0 := by
  apply Quad.ext
  · exact X6.eq_zero_of_zeros V fun e he => h e (by simp [zeros, he])
  · exact X6.eq_zero_of_zeros V fun e he => h e (by simp [zeros, he])

/-- **Residuals of an `Fp12` equation.** If every residual of `a - b` vanishes, `a = b`. -/
theorem eq_of_zeros {a b : X12} (h : ∀ e ∈ zeros (a - b), Ex.ev V e = 0) : ev V a = ev V b := by
  have := eq_zero_of_zeros V h
  rw [ev_sub] at this
  grind

end X12

theorem X2.eq_of_zeros (V : Val) {a b : X2} (h : ∀ e ∈ X2.zeros (a - b), Ex.ev V e = 0) :
    X2.ev V a = X2.ev V b := by
  have := X2.eq_zero_of_zeros V h
  rw [X2.ev_sub] at this
  grind

theorem X6.eq_of_zeros (V : Val) {a b : X6} (h : ∀ e ∈ X6.zeros (a - b), Ex.ev V e = 0) :
    X6.ev V a = X6.ev V b := by
  have := X6.eq_zero_of_zeros V h
  rw [X6.ev_sub] at this
  grind

end Dsig.Sidecar.Bls
