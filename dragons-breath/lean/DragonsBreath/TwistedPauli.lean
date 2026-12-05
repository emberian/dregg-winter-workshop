import Lean

/-!
# Twisted Pauli cocycles and ordered reconstruction

A standalone core-Lean development of the phase cocycle for
`G_k = F_2^k × F_2^k`.  The coefficient ring is allowed to be
noncommutative.  Nondegeneracy rules out every nontrivial `α`-regular
subgroup quotient algebra morphism; it does not rule out folding-compatible
idempotents.  A regular-subgroup quotient and a folding-compatible
idempotent are different operations.
-/

namespace DragonsBreath.TwistedPauli

open Lean.Grind

universe u

/-! ## The elementary Boolean symplectic space -/

abbrev Vec (k : Nat) := Fin k → Bool
abbrev G (k : Nat) := Vec k × Vec k

/-- Pointwise addition in `F_2^k`, written with the usual `+` notation. -/
instance vecAdd {k : Nat} : Add (Vec k) where
  add a b := fun i => a i ^^ b i

instance vecZero {k : Nat} : Zero (Vec k) where
  zero := fun _ => false

/-- Addition on `G_k` is pointwise XOR in both coordinates. -/
instance gAdd {k : Nat} : Add (G k) where
  add x y := (x.1 + y.1, x.2 + y.2)

instance gZero {k : Nat} : Zero (G k) where
  zero := (0, 0)

@[simp] theorem vec_add_apply {k : Nat} (a b : Vec k) (i : Fin k) :
    (a + b) i = (a i ^^ b i) := rfl

@[simp] theorem vec_zero_apply {k : Nat} (i : Fin k) :
    (0 : Vec k) i = false := rfl

@[simp] theorem g_add_fst {k : Nat} (x y : G k) : (x + y).1 = x.1 + y.1 := rfl
@[simp] theorem g_add_snd {k : Nat} (x y : G k) : (x + y).2 = x.2 + y.2 := rfl
@[simp] theorem g_zero_fst {k : Nat} : (0 : G k).1 = 0 := rfl
@[simp] theorem g_zero_snd {k : Nat} : (0 : G k).2 = 0 := rfl

@[simp] theorem vec_add_zero {k : Nat} (a : Vec k) : a + 0 = a := by
  funext i
  exact Bool.xor_false (a i)

@[simp] theorem vec_zero_add {k : Nat} (a : Vec k) : 0 + a = a := by
  funext i
  exact Bool.false_xor (a i)

@[simp] theorem g_add_zero {k : Nat} (x : G k) : x + 0 = x := by
  apply Prod.ext <;> simp

@[simp] theorem g_zero_add {k : Nat} (x : G k) : 0 + x = x := by
  apply Prod.ext <;> simp

theorem g_add_assoc {k : Nat} (x y z : G k) : x + y + z = x + (y + z) := by
  apply Prod.ext <;> · funext i; exact Bool.xor_assoc _ _ _

theorem g_add_comm {k : Nat} (x y : G k) : x + y = y + x := by
  apply Prod.ext <;> · funext i; exact Bool.xor_comm _ _

/-- The recursive Boolean dot product, with parity represented by XOR. -/
def boolDot : {k : Nat} → Vec k → Vec k → Bool
  | 0, _, _ => false
  | k + 1, a, b =>
      (a ⟨0, Nat.zero_lt_succ k⟩ && b ⟨0, Nat.zero_lt_succ k⟩) ^^
        boolDot (fun i : Fin k => a ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
          (fun i : Fin k => b ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

@[simp] theorem boolDot_zero {a b : Vec 0} : boolDot a b = false := rfl

@[simp] theorem boolDot_succ {k : Nat} (a b : Vec (k + 1)) :
    boolDot a b =
      ((a ⟨0, Nat.zero_lt_succ k⟩ && b ⟨0, Nat.zero_lt_succ k⟩) ^^
        boolDot (fun i : Fin k => a ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
          (fun i : Fin k => b ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) := rfl

@[simp] theorem boolDot_zero_left : ∀ {k : Nat} (a : Vec k), boolDot 0 a = false
  | 0, _ => rfl
  | k + 1, a => by
      rw [boolDot_succ]
      simp only [vec_zero_apply, Bool.false_and, Bool.false_xor]
      exact boolDot_zero_left (fun i : Fin k => a ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

@[simp] theorem boolDot_zero_right : ∀ {k : Nat} (a : Vec k), boolDot a 0 = false
  | 0, _ => rfl
  | k + 1, a => by
      rw [boolDot_succ]
      simp only [vec_zero_apply, Bool.and_false, Bool.false_xor]
      exact boolDot_zero_right (fun i : Fin k => a ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

/-- Bilinearity on the left, over `F_2`. -/
theorem boolDot_add_left : ∀ {k : Nat} (a b c : Vec k),
    boolDot (a + b) c = (boolDot a c ^^ boolDot b c)
  | 0, _, _, _ => rfl
  | k + 1, a, b, c => by
      rw [boolDot_succ, boolDot_succ, boolDot_succ]
      change (((a _ ^^ b _) && c _) ^^
        boolDot ((fun i : Fin k => a ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) +
          (fun i : Fin k => b ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩))
          (fun i : Fin k => c ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) = _
      rw [boolDot_add_left]
      rw [Bool.and_xor_distrib_right]
      cases a ⟨0, Nat.zero_lt_succ k⟩ && c ⟨0, Nat.zero_lt_succ k⟩ <;>
        cases b ⟨0, Nat.zero_lt_succ k⟩ && c ⟨0, Nat.zero_lt_succ k⟩ <;>
        cases boolDot (fun i : Fin k => a ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
          (fun i : Fin k => c ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) <;>
        cases boolDot (fun i : Fin k => b ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
          (fun i : Fin k => c ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) <;> rfl

theorem boolDot_comm : ∀ {k : Nat} (a b : Vec k), boolDot a b = boolDot b a
  | 0, _, _ => rfl
  | k + 1, a, b => by
      rw [boolDot_succ, boolDot_succ, boolDot_comm, Bool.and_comm]

/-- Bilinearity on the right, over `F_2`. -/
theorem boolDot_add_right {k : Nat} (a b c : Vec k) :
    boolDot a (b + c) = (boolDot a b ^^ boolDot a c) := by
  rw [boolDot_comm, boolDot_add_left, boolDot_comm b a, boolDot_comm c a]

/-- The computational basis vector in `F_2^k`. -/
def basisVec {k : Nat} (i : Fin k) : Vec k := fun j => j == i

@[simp] theorem basisVec_apply {k : Nat} (i j : Fin k) :
    basisVec i j = (j == i) := rfl

@[simp] theorem boolDot_basis_left : ∀ {k : Nat} (i : Fin k) (a : Vec k),
    boolDot (basisVec i) a = a i
  | 0, i, _ => i.elim0
  | k + 1, ⟨0, _⟩, a => by
      rw [boolDot_succ]
      have htail : boolDot
          (fun j : Fin k => basisVec ⟨0, Nat.zero_lt_succ k⟩
            ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
          (fun j : Fin k => a ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) = false := by
        rw [← boolDot_zero_left]
        apply congrArg (fun v => boolDot v
          (fun j : Fin k => a ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩))
        funext j
        simp [basisVec]
      have hhead : (basisVec ⟨0, Nat.zero_lt_succ k⟩ ⟨0, Nat.zero_lt_succ k⟩ &&
          a ⟨0, Nat.zero_lt_succ k⟩) = a ⟨0, Nat.zero_lt_succ k⟩ := by
        simp [basisVec]
      rw [hhead, htail, Bool.xor_false]
  | k + 1, ⟨i + 1, hi⟩, a => by
      rw [boolDot_succ]
      have hhead : (basisVec ⟨i + 1, hi⟩ ⟨0, Nat.zero_lt_succ k⟩ &&
          a ⟨0, Nat.zero_lt_succ k⟩) = false := by
        simp [basisVec]
      rw [hhead, Bool.false_xor]
      exact boolDot_basis_left ⟨i, Nat.lt_of_succ_lt_succ hi⟩
        (fun j : Fin k => a ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)

@[simp] theorem boolDot_basis_right {k : Nat} (i : Fin k) (a : Vec k) :
    boolDot a (basisVec i) = a i := by
  rw [boolDot_comm, boolDot_basis_left]

/-! ## Signs and the normalized cocycle -/

section Signs

variable {R : Type u}

/-- Embed a Boolean phase as `+1` or `-1` in an arbitrary ring. -/
def sign [Ring R] : Bool → R
  | false => 1
  | true => -1

@[simp] theorem sign_false [Ring R] : sign (R := R) false = 1 := rfl
@[simp] theorem sign_true [Ring R] : sign (R := R) true = -1 := rfl

theorem add_neg_cancel_core [Ring R] (a : R) : a + -a = 0 := by
  rw [Semiring.add_comm]
  exact Ring.neg_add_cancel a

theorem zero_add_core [Semiring R] (a : R) : 0 + a = a := by
  rw [Semiring.add_comm]
  exact Semiring.add_zero a

theorem neg_neg_core [Ring R] (a : R) : - -a = a := by
  calc
    - -a = - -a + 0 := (Semiring.add_zero _).symm
    _ = - -a + (-a + a) := by rw [Ring.neg_add_cancel]
    _ = (- -a + -a) + a := (Semiring.add_assoc _ _ _).symm
    _ = 0 + a := by rw [Ring.neg_add_cancel]
    _ = a := zero_add_core a

@[simp] theorem neg_one_mul_neg_one [Ring R] : (-1 : R) * (-1) = 1 := by
  rw [Ring.neg_mul, Ring.mul_neg, neg_neg_core, Semiring.one_mul]

/-- XOR of phases is multiplication of their ring signs. -/
theorem sign_xor [Ring R] (p q : Bool) :
    sign (R := R) (p ^^ q) = sign p * sign q := by
  cases p <;> cases q <;> simp [sign, Semiring.one_mul, Semiring.mul_one]

/-- Every phase sign is central, even when the coefficient ring is not commutative. -/
theorem sign_central [Ring R] (p : Bool) (a : R) : sign (R := R) p * a = a * sign p := by
  cases p
  · simp [sign, Semiring.one_mul, Semiring.mul_one]
  · simp [sign, Ring.neg_mul, Ring.mul_neg, Semiring.one_mul, Semiring.mul_one]

/-- `α((a,b),(c,d)) = (-1)^〈b,c〉`. -/
def alpha [Ring R] {k : Nat} (x y : G k) : R := sign (boolDot x.2 y.1)

@[simp] theorem alpha_zero_left [Ring R] {k : Nat} (x : G k) :
    alpha (R := R) 0 x = 1 := by simp [alpha]

@[simp] theorem alpha_zero_right [Ring R] {k : Nat} (x : G k) :
    alpha (R := R) x 0 = 1 := by simp [alpha]

theorem alpha_central [Ring R] {k : Nat} (x y : G k) (a : R) :
    alpha (R := R) x y * a = a * alpha x y := sign_central _ _

/--
The normalized 2-cocycle identity.  Together with `alpha_zero_left` and
`alpha_zero_right`, this says that `alpha` is a normalized 2-cocycle.  The
proof is precisely the identity needed below for `basisMul_assoc`: the two
ways of bracketing a product of three twisted basis elements have the same
phase and the same underlying sum in `G_k`.
-/
theorem symplectic_cocycle [Ring R] {k : Nat} (x y z : G k) :
    alpha (R := R) x y * alpha (x + y) z =
      alpha y z * alpha x (y + z) := by
  simp only [alpha, g_add_fst, g_add_snd, boolDot_add_left, boolDot_add_right,
    ← sign_xor]
  apply congrArg (sign (R := R))
  cases hbc : boolDot x.2 y.1 <;>
    cases hde : boolDot y.2 z.1 <;>
    cases hbe : boolDot x.2 z.1 <;> simp

/-- `ρ = α(x,y)α(y,x)` is the quotient `α(x,y)/α(y,x)` for signs. -/
def rho [Ring R] {k : Nat} (x y : G k) : R := alpha x y * alpha y x

/-- The exponent of the commutation sign. -/
def commutationParity {k : Nat} (x y : G k) : Bool :=
  boolDot x.2 y.1 ^^ boolDot y.2 x.1

theorem rho_eq_sign [Ring R] {k : Nat} (x y : G k) :
    rho (R := R) x y = sign (commutationParity x y) := by
  rw [rho, commutationParity, sign_xor]
  rfl

/-- A gauge assigns a central, self-inverse sign to each basis element. -/
abbrev SignGauge (k : Nat) := G k → Bool

/--
The explicitly rescaled cocycle.  Since `sign p = (sign p)⁻¹`, the final
factor is the inverse gauge at `x + y`.  All gauge factors are central, so
this formula is valid without commutativity of the coefficient ring.
-/
def gaugeRescaledAlpha [Ring R] {k : Nat} (lam : SignGauge k) (x y : G k) : R :=
  sign (lam x) * alpha x y * sign (lam y) * sign (lam (x + y))

/-- Every sign gauge is self-inverse, hence invertible in every ring. -/
theorem sign_gauge_mul_self [Ring R] {k : Nat} (lam : SignGauge k) (x : G k) :
    sign (R := R) (lam x) * sign (lam x) = 1 := by
  rw [← sign_xor, Bool.xor_self]
  rfl

/-- In the integer model, every gauge value is explicitly nonzero. -/
theorem int_sign_gauge_ne_zero {k : Nat} (lam : SignGauge k) (x : G k) :
    sign (R := Int) (lam x) ≠ 0 := by
  cases h : lam x <;> simp [sign]

/--
Gauge rescaling leaves the alternating commutation sign unchanged.  The
gauge at `x`, at `y`, and at `x + y` each occurs twice and cancels; this is
the coboundary-invariance calculation with multiplication order retained.
-/
theorem rho_gauge_rescaling_invariant [Ring R] {k : Nat} (lam : SignGauge k)
    (x y : G k) :
    gaugeRescaledAlpha (R := R) lam x y * gaugeRescaledAlpha lam y x = rho x y := by
  simp only [gaugeRescaledAlpha, rho, alpha, g_add_comm, ← sign_xor]
  apply congrArg (sign (R := R))
  simp [Bool.xor_comm, Bool.xor_left_comm]

/-! ## Associativity of the twisted basis product -/

/-- A basis element with a coefficient: `(x,a)` represents `e_x a`. -/
abbrev TwistedBasis (R : Type u) (k : Nat) := G k × R

/--
Multiplication of twisted basis elements.  The coefficient order is
`a * b * α(x,y)`; no commutation of `a` and `b` is used.
-/
def basisMul [Ring R] {k : Nat} (u v : TwistedBasis R k) : TwistedBasis R k :=
  (u.1 + v.1, u.2 * v.2 * alpha u.1 v.1)

def basisElement [Ring R] {k : Nat} (x : G k) : TwistedBasis R k := (x, 1)

@[simp] theorem basisElement_mul [Ring R] {k : Nat} (x y : G k) :
    basisMul (R := R) (basisElement x) (basisElement y) = (x + y, alpha x y) := by
  simp [basisMul, basisElement, Semiring.one_mul, Semiring.mul_one]

/--
Associativity of twisted basis multiplication.  This is the associative
algebra statement equivalent to the normalized cocycle identity above; the
key phase rewrite in the proof is literally `symplectic_cocycle`.
-/
theorem basisMul_assoc [Ring R] {k : Nat} (u v w : TwistedBasis R k) :
    basisMul (basisMul u v) w = basisMul u (basisMul v w) := by
  apply Prod.ext
  · exact g_add_assoc _ _ _
  · simp only [basisMul]
    calc
      u.2 * v.2 * alpha u.1 v.1 * w.2 * alpha (u.1 + v.1) w.1 =
          u.2 * v.2 * w.2 * (alpha u.1 v.1 * alpha (u.1 + v.1) w.1) := by
            have hcentral := alpha_central u.1 v.1 w.2
            rw [Semiring.mul_assoc (u.2 * v.2) (alpha u.1 v.1) w.2, hcentral]
            grind
      _ = u.2 * v.2 * w.2 * (alpha v.1 w.1 * alpha u.1 (v.1 + w.1)) := by
            rw [symplectic_cocycle]
      _ = u.2 * (v.2 * w.2 * alpha v.1 w.1) * alpha u.1 (v.1 + w.1) := by
            grind

end Signs

/-! ## Constructive nondegeneracy -/

/-- A nonzero vector has an explicitly located nonzero coordinate. -/
theorem exists_true_of_vec_ne_zero {k : Nat} {a : Vec k} (ha : a ≠ 0) :
    ∃ i, a i = true := by
  apply Decidable.byContradiction
  intro h
  apply ha
  funext i
  exact (Bool.not_eq_true (a i)).mp ((_root_.not_exists.mp h) i)

/-- A nonzero element of `G_k` has a nonzero coordinate on one of its sides. -/
theorem exists_nonzero_coordinate {k : Nat} {x : G k} (hx : x ≠ 0) :
    ∃ i, x.1 i = true ∨ x.2 i = true := by
  apply Decidable.byContradiction
  intro h
  apply hx
  apply Prod.ext <;> funext i
  · exact (Bool.not_eq_true (x.1 i)).mp
      ((_root_.not_or.mp ((_root_.not_exists.mp h) i)).1)
  · exact (Bool.not_eq_true (x.2 i)).mp
      ((_root_.not_or.mp ((_root_.not_exists.mp h) i)).2)

/-- If no coordinate is nonzero, both function coordinates are identically zero. -/
theorem eq_zero_of_no_nonzero_coordinate {k : Nat} {x : G k}
    (h : ¬ ∃ i, x.1 i = true ∨ x.2 i = true) : x = 0 := by
  apply Prod.ext <;> funext i
  · exact (Bool.not_eq_true (x.1 i)).mp
      ((_root_.not_or.mp ((_root_.not_exists.mp h) i)).1)
  · exact (Bool.not_eq_true (x.2 i)).mp
      ((_root_.not_or.mp ((_root_.not_exists.mp h) i)).2)

/--
Given a nonzero coordinate, choose the standard-basis partner on the
opposite side.  This is an executable witness extractor, not an existential
choice principle.
-/
def commutationWitness {k : Nat} (x : G k) (i : Fin k) : G k :=
  if x.1 i = true then (0, basisVec i) else (basisVec i, 0)

@[simp] theorem commutationWitness_parity {k : Nat} (x : G k) (i : Fin k)
    (hi : x.1 i = true ∨ x.2 i = true) :
    commutationParity x (commutationWitness x i) = true := by
  cases ha : x.1 i <;>
    simp_all [commutationWitness, commutationParity]

/-- Explicit nondegeneracy: every nonzero `x` has a partner with sign `-1`. -/
theorem commutation_nondegenerate {R : Type u} [Ring R] {k : Nat}
    {x : G k} (hx : x ≠ 0) : ∃ y, rho (R := R) x y = -1 := by
  obtain ⟨i, hi⟩ := exists_nonzero_coordinate hx
  refine ⟨commutationWitness x i, ?_⟩
  rw [rho_eq_sign, commutationWitness_parity x i hi]
  rfl

/-- The Boolean `α`-regular predicate: all commutation phases are `+1`. -/
def AlphaRegular {k : Nat} (x : G k) : Prop :=
  ∀ y, commutationParity x y = false

/-- Equivalently, the `α`-regular center contains only zero. -/
theorem alpha_regular_center {k : Nat} {x : G k} (hx : AlphaRegular x) : x = 0 := by
  by_cases h : ∃ i, x.1 i = true ∨ x.2 i = true
  · obtain ⟨i, hi⟩ := h
    have hfalse := hx (commutationWitness x i)
    rw [commutationWitness_parity x i hi] at hfalse
    exact Bool.noConfusion hfalse
  · exact eq_zero_of_no_nonzero_coordinate h

/--
Subgroup obstruction: a subset (in particular, a subgroup) all of whose
elements are `α`-regular is trivial.  Thus no nontrivial `α`-regular
subgroup can support the corresponding quotient algebra morphism.
-/
theorem alpha_regular_subgroup_obstruction {k : Nat} (H : G k → Prop)
    (hregular : ∀ x, H x → AlphaRegular x) : ∀ x, H x → x = 0 := by
  intro x hx
  exact alpha_regular_center (hregular x hx)

/-- The same center statement with the cocycle valued in `Int`. -/
theorem int_alpha_regular_center {k : Nat} {x : G k}
    (hx : ∀ y, rho (R := Int) x y = 1) : x = 0 := by
  by_cases h : ∃ i, x.1 i = true ∨ x.2 i = true
  · obtain ⟨i, hi⟩ := h
    have hr : rho (R := Int) x (commutationWitness x i) = -1 := by
      rw [rho_eq_sign, commutationWitness_parity x i hi]
      rfl
    have hone := hx (commutationWitness x i)
    rw [hr] at hone
    exact False.elim ((by decide : (-1 : Int) ≠ 1) hone)
  · exact eq_zero_of_no_nonzero_coordinate h

/-! ## Concrete executable witnesses -/

def pauliX : G 1 := (fun _ => true, fun _ => false)
def pauliZ : G 1 := (fun _ => false, fun _ => true)

@[simp] theorem concrete_pauli_parity : commutationParity pauliX pauliZ = true := by decide

@[simp] theorem concrete_pauli_rho : rho (R := Int) pauliX pauliZ = -1 := by decide

@[simp] theorem concrete_extracted_witness :
    commutationWitness pauliX ⟨0, Nat.zero_lt_succ 0⟩ = pauliZ := by
  apply Prod.ext
  · rfl
  · funext i
    have hi : i = ⟨0, Nat.zero_lt_succ 0⟩ := Subsingleton.elim _ _
    subst i
    rfl


/-! ## Ordered identities in a noncommutative ring -/

section OrderedRing

variable {R : Type u}

/-- The two-oriented product identity, preserving every multiplication order. -/
theorem oriented_product_identity [Ring R] (a eL fL eR fR : R) :
    (a * eL + fL) * (eR * a + fR) =
      a * (eL * eR) * a + a * (eL * fR) + (fL * eR) * a + fL * fR := by
  grind

theorem add_add_add_comm_core [Semiring R] (a b c d : R) :
    (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Semiring.add_assoc, ← Semiring.add_assoc b c d, Semiring.add_comm b c,
    Semiring.add_assoc c b d, ← Semiring.add_assoc a c]

/--
Two-oriented-instance matrix-triple reconstruction.  The order of all ring
products is exactly the order in the hypotheses and conclusion.
-/
theorem matrix_triple_reconstruction [Ring R]
    (A0 A1 B0 B1 C0 C1 U0 U1 V0 V1 : R)
    (hC0 : C0 = A0 * B0 + U0 + V0)
    (hC1 : C1 = A1 * B1 + U1 + V1)
    (hU : U0 + U1 = A0 * B1)
    (hV : V0 + V1 = A1 * B0) :
    C0 + C1 = (A0 + A1) * (B0 + B1) := by
  rw [hC0, hC1]
  calc
    A0 * B0 + U0 + V0 + (A1 * B1 + U1 + V1) =
        A0 * B0 + A1 * B1 + (U0 + U1) + (V0 + V1) := by grind
    _ = A0 * B0 + A1 * B1 + A0 * B1 + A1 * B0 := by rw [hU, hV]
    _ = (A0 + A1) * (B0 + B1) := by grind

/-- Four additive shares reconstruct one ordered, cocycle-scaled basis product. -/
theorem basis_cocycle_additive_shares [Ring R] {k : Nat} (x y : G k)
    (a0 a1 b0 b1 : R) :
    (basisMul (x, a0) (y, b0)).2 + (basisMul (x, a0) (y, b1)).2 +
        ((basisMul (x, a1) (y, b0)).2 + (basisMul (x, a1) (y, b1)).2) =
      (basisMul (x, a0 + a1) (y, b0 + b1)).2 := by
  simp only [basisMul]
  grind

end OrderedRing


end DragonsBreath.TwistedPauli
