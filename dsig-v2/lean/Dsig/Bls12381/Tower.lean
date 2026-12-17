/-!
# `Dsig.Bls12381.Tower` — quadratic and cubic extensions of a commutative ring

`Quad K β` is `K[u]/(u² - β)` and `Cubic K ξ` is `K[v]/(v³ - ξ)`, both over any
`Lean.Grind.CommRing K`, each again a `Lean.Grind.CommRing` (the laws are proved by `grind`'s ring
normaliser, coordinate by coordinate). BLS12-381's tower is three of these steps
(`Dsig.Bls12381.Field`). `ι` embeds the base ring as a ring map; `gen` is the adjoined element; every
element is `ι c0 + ι c1 * gen` (`eq_decomp`), and its cubic counterpart.

`Quad.conj` is `c0 - c1 u`; `x * conj x = ι (c0² - β c1²)` (`mul_conj`).

`powBin` is square-and-multiply over the bits of the exponent, the power that runs and that the
kernel evaluates; `powBin_eq` shows it is the ring's power. `pow_mul` and `neg_one_pow_odd` are the
power laws the Frobenius argument uses.
-/

namespace Dsig.Bls12381

open Lean.Grind

set_option autoImplicit false

attribute [local instance] Semiring.natCast Ring.intCast

/-! ## Powers in a commutative ring -/

section Powers

variable {α : Type} [CommRing α]

theorem pow_mul' (a : α) (m : Nat) : ∀ n : Nat, a ^ (m * n) = (a ^ m) ^ n
  | 0 => by rw [Nat.mul_zero, Semiring.pow_zero, Semiring.pow_zero]
  | n + 1 => by rw [Nat.mul_succ, Semiring.pow_add, pow_mul' a m n, Semiring.pow_succ]

theorem one_pow' : ∀ n : Nat, (1 : α) ^ n = 1
  | 0 => Semiring.pow_zero _
  | n + 1 => by rw [Semiring.pow_succ, one_pow' n, Semiring.mul_one]

theorem neg_one_pow_two : ((-1 : α)) ^ 2 = 1 := by
  rw [Semiring.pow_two]; grind

theorem neg_one_pow_odd (k : Nat) : ((-1 : α)) ^ (2 * k + 1) = -1 := by
  rw [Semiring.pow_succ, pow_mul', neg_one_pow_two, one_pow']; grind

theorem neg_pow_odd (a : α) (k : Nat) : (-a) ^ (2 * k + 1) = -(a ^ (2 * k + 1)) := by
  rw [show -a = (-1) * a by grind, CommSemiring.mul_pow, neg_one_pow_odd]; grind

/-- Square-and-multiply with `k` rounds: `powGo k b e acc = acc * b ^ e` when `e < 2^k`. -/
def powGo : Nat → α → Nat → α → α
  | 0, _, _, acc => acc
  | k + 1, b, e, acc => powGo k (b * b) (e / 2) (if e % 2 = 1 then acc * b else acc)

/-- `a ^ e` by square-and-multiply over the bits of `e`. -/
def powBin (a : α) (e : Nat) : α := powGo (e.log2 + 1) a e 1

theorem powGo_eq : ∀ (k : Nat) (b : α) (e : Nat) (acc : α), e < 2 ^ k →
    powGo k b e acc = acc * b ^ e
  | 0, b, e, acc, h => by
    have : e = 0 := by simp at h; omega
    subst this; rw [Semiring.pow_zero, Semiring.mul_one]; rfl
  | k + 1, b, e, acc, h => by
    rw [powGo, powGo_eq k _ _ _ (by rw [Nat.pow_succ] at h; omega)]
    have hsq : (b * b) ^ (e / 2) = b ^ (2 * (e / 2)) := by
      rw [pow_mul', Semiring.pow_two]
    rw [hsq]
    have he := Nat.div_add_mod e 2
    split
    · next hodd =>
      conv => rhs; rw [← he, hodd, Semiring.pow_add, Semiring.pow_one]
      grind
    · next heven =>
      have h0 : e % 2 = 0 := by omega
      conv => rhs; rw [← he, h0, Nat.add_zero]

theorem powBin_eq (a : α) (e : Nat) : powBin a e = a ^ e := by
  rw [powBin, powGo_eq _ _ _ _ Nat.lt_log2_self, Semiring.one_mul]

end Powers

/-! ## Quadratic extensions -/

/-- `K[u]/(u² - β)`: the element `c0 + c1 u`. -/
structure Quad (K : Type) (β : K) where
  c0 : K
  c1 : K
  deriving DecidableEq, Repr

namespace Quad

variable {K : Type} [CommRing K] {β : K}

omit [CommRing K] in
@[ext] theorem ext {a b : Quad K β} (h0 : a.c0 = b.c0) (h1 : a.c1 = b.c1) : a = b := by
  cases a; cases b; simp_all

instance : Add (Quad K β) := ⟨fun a b => ⟨a.c0 + b.c0, a.c1 + b.c1⟩⟩
instance : Sub (Quad K β) := ⟨fun a b => ⟨a.c0 - b.c0, a.c1 - b.c1⟩⟩
instance : Neg (Quad K β) := ⟨fun a => ⟨-a.c0, -a.c1⟩⟩
instance : Mul (Quad K β) :=
  ⟨fun a b => ⟨a.c0 * b.c0 + β * (a.c1 * b.c1), a.c0 * b.c1 + a.c1 * b.c0⟩⟩
instance : NatCast (Quad K β) := ⟨fun n => ⟨(n : K), 0⟩⟩
instance : IntCast (Quad K β) := ⟨fun i => ⟨(i : K), 0⟩⟩
instance (n : Nat) : OfNat (Quad K β) n := ⟨⟨OfNat.ofNat n, 0⟩⟩
instance : SMul Nat (Quad K β) := ⟨fun n a => (n : Quad K β) * a⟩
instance : SMul Int (Quad K β) := ⟨fun i a => (i : Quad K β) * a⟩

/-- Unary power, the definition the ring laws state; `powBin` is the one that runs. -/
def npow (a : Quad K β) : Nat → Quad K β
  | 0 => 1
  | n + 1 => npow a n * a

instance : HPow (Quad K β) Nat (Quad K β) := ⟨npow⟩

@[simp] theorem add_c0 (a b : Quad K β) : (a + b).c0 = a.c0 + b.c0 := rfl
@[simp] theorem add_c1 (a b : Quad K β) : (a + b).c1 = a.c1 + b.c1 := rfl
@[simp] theorem sub_c0 (a b : Quad K β) : (a - b).c0 = a.c0 - b.c0 := rfl
@[simp] theorem sub_c1 (a b : Quad K β) : (a - b).c1 = a.c1 - b.c1 := rfl
@[simp] theorem neg_c0 (a : Quad K β) : (-a).c0 = -a.c0 := rfl
@[simp] theorem neg_c1 (a : Quad K β) : (-a).c1 = -a.c1 := rfl
@[simp] theorem mul_c0 (a b : Quad K β) : (a * b).c0 = a.c0 * b.c0 + β * (a.c1 * b.c1) := rfl
@[simp] theorem mul_c1 (a b : Quad K β) : (a * b).c1 = a.c0 * b.c1 + a.c1 * b.c0 := rfl
@[simp] theorem natCast_c0 (n : Nat) : (n : Quad K β).c0 = (n : K) := rfl
@[simp] theorem natCast_c1 (n : Nat) : (n : Quad K β).c1 = 0 := rfl
@[simp] theorem intCast_c0 (i : Int) : (i : Quad K β).c0 = (i : K) := rfl
@[simp] theorem intCast_c1 (i : Int) : (i : Quad K β).c1 = 0 := rfl
@[simp] theorem ofNat_c0 (n : Nat) : (OfNat.ofNat n : Quad K β).c0 = (OfNat.ofNat n : K) := rfl
@[simp] theorem ofNat_c1 (n : Nat) : (OfNat.ofNat n : Quad K β).c1 = 0 := rfl

@[simp] theorem one_c0 : (1 : Quad K β).c0 = 1 := rfl
@[simp] theorem one_c1 : (1 : Quad K β).c1 = 0 := rfl
@[simp] theorem zero_c0 : (0 : Quad K β).c0 = 0 := rfl
@[simp] theorem zero_c1 : (0 : Quad K β).c1 = 0 := rfl

theorem add_zero' (a : Quad K β) : a + 0 = a := by ext <;> simp <;> grind
theorem add_comm' (a b : Quad K β) : a + b = b + a := by ext <;> simp <;> grind
theorem add_assoc' (a b c : Quad K β) : a + b + c = a + (b + c) := by ext <;> simp <;> grind
theorem mul_assoc' (a b c : Quad K β) : a * b * c = a * (b * c) := by ext <;> simp <;> grind
theorem mul_one' (a : Quad K β) : a * 1 = a := by ext <;> simp <;> grind
theorem one_mul' (a : Quad K β) : 1 * a = a := by ext <;> simp <;> grind
theorem left_distrib' (a b c : Quad K β) : a * (b + c) = a * b + a * c := by ext <;> simp <;> grind
theorem right_distrib' (a b c : Quad K β) : (a + b) * c = a * c + b * c := by ext <;> simp <;> grind
theorem zero_mul' (a : Quad K β) : 0 * a = 0 := by ext <;> simp <;> grind
theorem mul_zero' (a : Quad K β) : a * 0 = 0 := by ext <;> simp <;> grind
theorem mul_comm' (a b : Quad K β) : a * b = b * a := by ext <;> simp <;> grind
theorem ofNat_succ' (n : Nat) : (OfNat.ofNat (n + 1) : Quad K β) = OfNat.ofNat n + 1 := by
  ext <;> simp only [ofNat_c0, ofNat_c1, add_c0, add_c1, one_c0, one_c1] <;>
    first | exact Semiring.ofNat_succ n | grind
theorem ofNat_eq_natCast' (n : Nat) : (OfNat.ofNat n : Quad K β) = (n : Quad K β) := by
  ext <;> simp only [ofNat_c0, ofNat_c1, natCast_c0, natCast_c1] <;>
    first | exact Semiring.ofNat_eq_natCast n | rfl
theorem neg_add_cancel' (a : Quad K β) : -a + a = 0 := by ext <;> simp <;> grind
theorem sub_eq_add_neg' (a b : Quad K β) : a - b = a + -b := by ext <;> simp <;> grind
theorem intCast_neg' (i : Int) : (((-i : Int)) : Quad K β) = -(i : Quad K β) := by
  ext <;> simp [Ring.intCast_neg] <;> grind
theorem neg_zsmul' (i : Int) (a : Quad K β) : ((-i : Int) : Quad K β) * a = -((i : Quad K β) * a) := by
  rw [intCast_neg']; ext <;> simp <;> grind
theorem intCast_natCast' (n : Nat) : (((n : Int)) : Quad K β) = (n : Quad K β) := by
  ext <;> simp [Ring.intCast_natCast]
theorem intCast_ofNat' (n : Nat) : ((OfNat.ofNat n : Int) : Quad K β) = (OfNat.ofNat n : Quad K β) := by
  ext <;> simp [Ring.intCast_ofNat]

instance instCommRing : CommRing (Quad K β) where
  nsmul := ⟨fun n a => (n : Quad K β) * a⟩
  zsmul := ⟨fun i a => (i : Quad K β) * a⟩
  npow := ⟨npow⟩
  add_zero := add_zero'
  add_comm := add_comm'
  add_assoc := add_assoc'
  mul_assoc := mul_assoc'
  mul_one := mul_one'
  one_mul := one_mul'
  left_distrib := left_distrib'
  right_distrib := right_distrib'
  zero_mul := zero_mul'
  mul_zero := mul_zero'
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  ofNat_succ := ofNat_succ'
  ofNat_eq_natCast := ofNat_eq_natCast'
  nsmul_eq_natCast_mul _ _ := rfl
  neg_add_cancel := neg_add_cancel'
  sub_eq_add_neg := sub_eq_add_neg'
  neg_zsmul := neg_zsmul'
  zsmul_natCast_eq_nsmul n a := by
    show ((n : Int) : Quad K β) * a = (n : Quad K β) * a
    rw [intCast_natCast']
  intCast_ofNat := intCast_ofNat'
  intCast_neg := intCast_neg'
  mul_comm := mul_comm'


/-- The base ring inside the extension. -/
def ι (a : K) : Quad K β := ⟨a, 0⟩

/-- The adjoined square root of `β`. -/
def gen : Quad K β := ⟨0, 1⟩

@[simp] theorem ι_c0 (a : K) : (ι a : Quad K β).c0 = a := rfl
@[simp] theorem ι_c1 (a : K) : (ι a : Quad K β).c1 = 0 := rfl
@[simp] theorem gen_c0 : (gen : Quad K β).c0 = 0 := rfl
@[simp] theorem gen_c1 : (gen : Quad K β).c1 = 1 := rfl

theorem ι_add (a b : K) : (ι (a + b) : Quad K β) = ι a + ι b := by ext <;> simp <;> grind
theorem ι_mul (a b : K) : (ι (a * b) : Quad K β) = ι a * ι b := by ext <;> simp <;> grind
theorem ι_neg (a : K) : (ι (-a) : Quad K β) = -ι a := by ext <;> simp <;> grind
theorem ι_one : (ι 1 : Quad K β) = 1 := rfl
theorem ι_zero : (ι 0 : Quad K β) = 0 := rfl

theorem ι_pow (a : K) : ∀ n : Nat, (ι (a ^ n) : Quad K β) = ι a ^ n
  | 0 => by rw [Semiring.pow_zero, Semiring.pow_zero]; rfl
  | n + 1 => by rw [Semiring.pow_succ, Semiring.pow_succ, ι_mul, ι_pow a n]

theorem ι_mul_c0 (a : K) (y : Quad K β) : (ι a * y).c0 = a * y.c0 := by simp; grind

theorem gen_sq : (gen : Quad K β) * gen = ι β := by ext <;> simp <;> grind

theorem eq_decomp (x : Quad K β) : x = ι x.c0 + ι x.c1 * gen := by ext <;> simp <;> grind

theorem ι_injective {a b : K} (h : (ι a : Quad K β) = ι b) : a = b := congrArg Quad.c0 h

/-- `c0 - c1 u`. -/
def conj (x : Quad K β) : Quad K β := ⟨x.c0, -x.c1⟩

@[simp] theorem conj_c0 (x : Quad K β) : (conj x).c0 = x.c0 := rfl
@[simp] theorem conj_c1 (x : Quad K β) : (conj x).c1 = -x.c1 := rfl

theorem conj_eq (x : Quad K β) : conj x = ι x.c0 - ι x.c1 * gen := by ext <;> simp <;> grind

theorem mul_conj (x : Quad K β) : x * conj x = ι (x.c0 * x.c0 - β * (x.c1 * x.c1)) := by
  ext <;> simp <;> grind

end Quad

/-! ## Cubic extensions -/

/-- `K[v]/(v³ - ξ)`: the element `c0 + c1 v + c2 v²`. -/
structure Cubic (K : Type) (ξ : K) where
  c0 : K
  c1 : K
  c2 : K
  deriving DecidableEq, Repr

namespace Cubic

variable {K : Type} [CommRing K] {ξ : K}

omit [CommRing K] in
@[ext] theorem ext {a b : Cubic K ξ} (h0 : a.c0 = b.c0) (h1 : a.c1 = b.c1) (h2 : a.c2 = b.c2) :
    a = b := by
  cases a; cases b; simp_all

instance : Add (Cubic K ξ) := ⟨fun a b => ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2⟩⟩
instance : Sub (Cubic K ξ) := ⟨fun a b => ⟨a.c0 - b.c0, a.c1 - b.c1, a.c2 - b.c2⟩⟩
instance : Neg (Cubic K ξ) := ⟨fun a => ⟨-a.c0, -a.c1, -a.c2⟩⟩
instance : Mul (Cubic K ξ) :=
  ⟨fun a b => ⟨a.c0 * b.c0 + ξ * (a.c1 * b.c2 + a.c2 * b.c1),
    a.c0 * b.c1 + a.c1 * b.c0 + ξ * (a.c2 * b.c2),
    a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0⟩⟩
instance : NatCast (Cubic K ξ) := ⟨fun n => ⟨(n : K), 0, 0⟩⟩
instance : IntCast (Cubic K ξ) := ⟨fun i => ⟨(i : K), 0, 0⟩⟩
instance (n : Nat) : OfNat (Cubic K ξ) n := ⟨⟨OfNat.ofNat n, 0, 0⟩⟩
instance : SMul Nat (Cubic K ξ) := ⟨fun n a => (n : Cubic K ξ) * a⟩
instance : SMul Int (Cubic K ξ) := ⟨fun i a => (i : Cubic K ξ) * a⟩

/-- Unary power, the definition the ring laws state; `powBin` is the one that runs. -/
def npow (a : Cubic K ξ) : Nat → Cubic K ξ
  | 0 => 1
  | n + 1 => npow a n * a

instance : HPow (Cubic K ξ) Nat (Cubic K ξ) := ⟨npow⟩

@[simp] theorem add_c0 (a b : Cubic K ξ) : (a + b).c0 = a.c0 + b.c0 := rfl
@[simp] theorem add_c1 (a b : Cubic K ξ) : (a + b).c1 = a.c1 + b.c1 := rfl
@[simp] theorem add_c2 (a b : Cubic K ξ) : (a + b).c2 = a.c2 + b.c2 := rfl
@[simp] theorem sub_c0 (a b : Cubic K ξ) : (a - b).c0 = a.c0 - b.c0 := rfl
@[simp] theorem sub_c1 (a b : Cubic K ξ) : (a - b).c1 = a.c1 - b.c1 := rfl
@[simp] theorem sub_c2 (a b : Cubic K ξ) : (a - b).c2 = a.c2 - b.c2 := rfl
@[simp] theorem neg_c0 (a : Cubic K ξ) : (-a).c0 = -a.c0 := rfl
@[simp] theorem neg_c1 (a : Cubic K ξ) : (-a).c1 = -a.c1 := rfl
@[simp] theorem neg_c2 (a : Cubic K ξ) : (-a).c2 = -a.c2 := rfl
@[simp] theorem mul_c0 (a b : Cubic K ξ) :
    (a * b).c0 = a.c0 * b.c0 + ξ * (a.c1 * b.c2 + a.c2 * b.c1) := rfl
@[simp] theorem mul_c1 (a b : Cubic K ξ) :
    (a * b).c1 = a.c0 * b.c1 + a.c1 * b.c0 + ξ * (a.c2 * b.c2) := rfl
@[simp] theorem mul_c2 (a b : Cubic K ξ) :
    (a * b).c2 = a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0 := rfl
@[simp] theorem natCast_c0 (n : Nat) : (n : Cubic K ξ).c0 = (n : K) := rfl
@[simp] theorem natCast_c1 (n : Nat) : (n : Cubic K ξ).c1 = 0 := rfl
@[simp] theorem natCast_c2 (n : Nat) : (n : Cubic K ξ).c2 = 0 := rfl
@[simp] theorem intCast_c0 (i : Int) : (i : Cubic K ξ).c0 = (i : K) := rfl
@[simp] theorem intCast_c1 (i : Int) : (i : Cubic K ξ).c1 = 0 := rfl
@[simp] theorem intCast_c2 (i : Int) : (i : Cubic K ξ).c2 = 0 := rfl
@[simp] theorem ofNat_c0 (n : Nat) : (OfNat.ofNat n : Cubic K ξ).c0 = (OfNat.ofNat n : K) := rfl
@[simp] theorem ofNat_c1 (n : Nat) : (OfNat.ofNat n : Cubic K ξ).c1 = 0 := rfl
@[simp] theorem ofNat_c2 (n : Nat) : (OfNat.ofNat n : Cubic K ξ).c2 = 0 := rfl

@[simp] theorem one_c0 : (1 : Cubic K ξ).c0 = 1 := rfl
@[simp] theorem one_c1 : (1 : Cubic K ξ).c1 = 0 := rfl
@[simp] theorem one_c2 : (1 : Cubic K ξ).c2 = 0 := rfl
@[simp] theorem zero_c0 : (0 : Cubic K ξ).c0 = 0 := rfl
@[simp] theorem zero_c1 : (0 : Cubic K ξ).c1 = 0 := rfl
@[simp] theorem zero_c2 : (0 : Cubic K ξ).c2 = 0 := rfl

theorem add_zero' (a : Cubic K ξ) : a + 0 = a := by ext <;> simp <;> grind
theorem add_comm' (a b : Cubic K ξ) : a + b = b + a := by ext <;> simp <;> grind
theorem add_assoc' (a b c : Cubic K ξ) : a + b + c = a + (b + c) := by ext <;> simp <;> grind
theorem mul_assoc' (a b c : Cubic K ξ) : a * b * c = a * (b * c) := by ext <;> simp <;> grind
theorem mul_one' (a : Cubic K ξ) : a * 1 = a := by ext <;> simp <;> grind
theorem one_mul' (a : Cubic K ξ) : 1 * a = a := by ext <;> simp <;> grind
theorem left_distrib' (a b c : Cubic K ξ) : a * (b + c) = a * b + a * c := by ext <;> simp <;> grind
theorem right_distrib' (a b c : Cubic K ξ) : (a + b) * c = a * c + b * c := by ext <;> simp <;> grind
theorem zero_mul' (a : Cubic K ξ) : 0 * a = 0 := by ext <;> simp <;> grind
theorem mul_zero' (a : Cubic K ξ) : a * 0 = 0 := by ext <;> simp <;> grind
theorem mul_comm' (a b : Cubic K ξ) : a * b = b * a := by ext <;> simp <;> grind
theorem ofNat_succ' (n : Nat) : (OfNat.ofNat (n + 1) : Cubic K ξ) = OfNat.ofNat n + 1 := by
  ext <;> simp only [ofNat_c0, ofNat_c1, add_c0, add_c1, one_c0, one_c1, ofNat_c2, add_c2, one_c2] <;>
    first | exact Semiring.ofNat_succ n | grind
theorem ofNat_eq_natCast' (n : Nat) : (OfNat.ofNat n : Cubic K ξ) = (n : Cubic K ξ) := by
  ext <;> simp only [ofNat_c0, ofNat_c1, natCast_c0, natCast_c1, ofNat_c2, natCast_c2] <;>
    first | exact Semiring.ofNat_eq_natCast n | rfl
theorem neg_add_cancel' (a : Cubic K ξ) : -a + a = 0 := by ext <;> simp <;> grind
theorem sub_eq_add_neg' (a b : Cubic K ξ) : a - b = a + -b := by ext <;> simp <;> grind
theorem intCast_neg' (i : Int) : (((-i : Int)) : Cubic K ξ) = -(i : Cubic K ξ) := by
  ext <;> simp [Ring.intCast_neg] <;> grind
theorem neg_zsmul' (i : Int) (a : Cubic K ξ) : ((-i : Int) : Cubic K ξ) * a = -((i : Cubic K ξ) * a) := by
  rw [intCast_neg']; ext <;> simp <;> grind
theorem intCast_natCast' (n : Nat) : (((n : Int)) : Cubic K ξ) = (n : Cubic K ξ) := by
  ext <;> simp [Ring.intCast_natCast]
theorem intCast_ofNat' (n : Nat) : ((OfNat.ofNat n : Int) : Cubic K ξ) = (OfNat.ofNat n : Cubic K ξ) := by
  ext <;> simp [Ring.intCast_ofNat]

instance instCommRing : CommRing (Cubic K ξ) where
  nsmul := ⟨fun n a => (n : Cubic K ξ) * a⟩
  zsmul := ⟨fun i a => (i : Cubic K ξ) * a⟩
  npow := ⟨npow⟩
  add_zero := add_zero'
  add_comm := add_comm'
  add_assoc := add_assoc'
  mul_assoc := mul_assoc'
  mul_one := mul_one'
  one_mul := one_mul'
  left_distrib := left_distrib'
  right_distrib := right_distrib'
  zero_mul := zero_mul'
  mul_zero := mul_zero'
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  ofNat_succ := ofNat_succ'
  ofNat_eq_natCast := ofNat_eq_natCast'
  nsmul_eq_natCast_mul _ _ := rfl
  neg_add_cancel := neg_add_cancel'
  sub_eq_add_neg := sub_eq_add_neg'
  neg_zsmul := neg_zsmul'
  zsmul_natCast_eq_nsmul n a := by
    show ((n : Int) : Cubic K ξ) * a = (n : Cubic K ξ) * a
    rw [intCast_natCast']
  intCast_ofNat := intCast_ofNat'
  intCast_neg := intCast_neg'
  mul_comm := mul_comm'


/-- The base ring inside the extension. -/
def ι (a : K) : Cubic K ξ := ⟨a, 0, 0⟩

/-- The adjoined cube root of `ξ`. -/
def gen : Cubic K ξ := ⟨0, 1, 0⟩

@[simp] theorem ι_c0 (a : K) : (ι a : Cubic K ξ).c0 = a := rfl
@[simp] theorem ι_c1 (a : K) : (ι a : Cubic K ξ).c1 = 0 := rfl
@[simp] theorem ι_c2 (a : K) : (ι a : Cubic K ξ).c2 = 0 := rfl
@[simp] theorem gen_c0 : (gen : Cubic K ξ).c0 = 0 := rfl
@[simp] theorem gen_c1 : (gen : Cubic K ξ).c1 = 1 := rfl
@[simp] theorem gen_c2 : (gen : Cubic K ξ).c2 = 0 := rfl

theorem ι_add (a b : K) : (ι (a + b) : Cubic K ξ) = ι a + ι b := by ext <;> simp <;> grind
theorem ι_mul (a b : K) : (ι (a * b) : Cubic K ξ) = ι a * ι b := by ext <;> simp <;> grind
theorem ι_neg (a : K) : (ι (-a) : Cubic K ξ) = -ι a := by ext <;> simp <;> grind
theorem ι_one : (ι 1 : Cubic K ξ) = 1 := rfl
theorem ι_zero : (ι 0 : Cubic K ξ) = 0 := rfl

theorem ι_pow (a : K) : ∀ n : Nat, (ι (a ^ n) : Cubic K ξ) = ι a ^ n
  | 0 => by rw [Semiring.pow_zero, Semiring.pow_zero]; rfl
  | n + 1 => by rw [Semiring.pow_succ, Semiring.pow_succ, ι_mul, ι_pow a n]

theorem gen_cube : (gen : Cubic K ξ) * gen * gen = ι ξ := by ext <;> simp <;> grind

theorem eq_decomp (x : Cubic K ξ) : x = ι x.c0 + ι x.c1 * gen + ι x.c2 * (gen * gen) := by
  ext <;> simp <;> grind

theorem ι_injective {a b : K} (h : (ι a : Cubic K ξ) = ι b) : a = b := congrArg Cubic.c0 h

end Cubic

end Dsig.Bls12381
