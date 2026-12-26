import Dsig.Curves.Chord

/-! # Scalar arithmetic for the affine chord law -/

namespace Dsig.Curves.Chord.Model

open Lean.Grind Dsig.Bls12381
set_option autoImplicit false
variable {F : Type} [CommRing F] [FieldInv F] [DecidableEq F]

structure Point (E : Model F) where
  val : Pt F
  onCurve : E.On val

variable {E : Model F}

instance : OfNat E.Point 0 := ⟨⟨.inf, E.on_inf⟩⟩
instance : Add E.Point := ⟨fun P Q => ⟨E.plus P.val Q.val, E.plus_on P.onCurve Q.onCurve⟩⟩
instance : Neg E.Point := ⟨fun P => ⟨Pt.neg P.val, E.neg_on P.onCurve⟩⟩

omit [DecidableEq F] in
theorem ext {P Q : E.Point} (h : P.val = Q.val) : P = Q := by
  cases P; cases Q; congr

@[simp] theorem zero_add (P : E.Point) : 0 + P = P := ext (E.inf_plus _)
@[simp] theorem add_zero (P : E.Point) : P + 0 = P := ext (E.plus_inf _)
@[simp] theorem add_neg (P : E.Point) : P + -P = 0 := ext (E.plus_neg _)
theorem comm (P Q : E.Point) : P + Q = Q + P := ext (E.plus_comm P.onCurve Q.onCurve)
theorem assoc (P Q R : E.Point) : P + Q + R = P + (Q + R) :=
  ext (E.plus_assoc P.onCurve Q.onCurve R.onCurve)

theorem swap (P Q R : E.Point) : P + (Q + R) = Q + (P + R) := by
  rw [← assoc, comm P Q, assoc]

theorem pair (P Q R S : E.Point) : P + Q + (R + S) = P + R + (Q + S) := by
  rw [assoc, swap Q R, assoc P R]

theorem cancel_right {P Q R : E.Point} (h : P + R = Q + R) : P = Q := by
  have := congrArg (fun X => X + -R) h
  simpa only [assoc, add_neg, add_zero] using this

theorem cancel_left {P Q R : E.Point} (h : R + P = R + Q) : P = Q :=
  cancel_right ((comm _ _).trans (h.trans (comm _ _)))

theorem neg_unique {P Q : E.Point} (h : P + Q = 0) : Q = -P :=
  cancel_left (h.trans (add_neg P).symm)

@[simp] theorem neg_neg (P : E.Point) : - -P = P :=
  (neg_unique ((comm _ _).trans (add_neg P))).symm

@[simp] theorem neg_zero : -(0 : E.Point) = 0 := (neg_unique (zero_add 0)).symm

theorem neg_sum (P Q : E.Point) : -(P + Q) = -P + -Q :=
  (neg_unique (by rw [pair, add_neg, add_neg, add_zero])).symm

def mul : Nat → E.Point → E.Point
  | 0, _ => 0
  | k+1, P => mul k P + P

@[simp] theorem mul_zero (P : E.Point) : mul 0 P = 0 := rfl
@[simp] theorem mul_one (P : E.Point) : mul 1 P = P := zero_add P
theorem mul_succ (k : Nat) (P : E.Point) : mul (k+1) P = mul k P + P := rfl

@[simp] theorem zero_mul (k : Nat) : mul k (0 : E.Point) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [mul_succ, ih, add_zero]

theorem sum_mul (k l : Nat) (P : E.Point) : mul (k+l) P = mul k P + mul l P := by
  induction l with
  | zero => simp
  | succ l ih => rw [← Nat.add_assoc, mul_succ, ih, assoc, mul_succ]

theorem mul_sum (k : Nat) (P Q : E.Point) : mul k (P+Q) = mul k P + mul k Q := by
  induction k with
  | zero => simp
  | succ k ih => rw [mul_succ, ih, pair, mul_succ, mul_succ]

theorem mul_neg (k : Nat) (P : E.Point) : mul k (-P) = -mul k P :=
  neg_unique (by rw [← mul_sum, add_neg, zero_mul])

theorem prod_mul (k l : Nat) (P : E.Point) : mul (k*l) P = mul k (mul l P) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.succ_mul, sum_mul, ih, mul_succ]

theorem mul_mod {n : Nat} {P : E.Point} (hn : mul n P = 0) (k : Nat) :
    mul (k % n) P = mul k P := by
  have h := congrArg (fun m => mul m P) (Nat.mod_add_div k n)
  rw [sum_mul, Nat.mul_comm n, prod_mul, hn, zero_mul, add_zero] at h
  exact h

theorem bit_mul (k : Nat) (P : E.Point) :
    mul k P = mul (k/2) P + mul (k/2) P + (if k%2 = 1 then P else 0) := by
  have h : k/2+k/2+k%2 = k := by omega
  conv => lhs; rw [← h, sum_mul, sum_mul]
  rcases (by omega : k%2 = 0 ∨ k%2 = 1) with e|e <;> simp [e]

theorem plus_a0 (ha : E.a = 0) (P Q : Pt F) : E.plus P Q = Pt.add P Q := by
  cases P <;> cases Q <;> try rfl
  simp only [plus, Pt.add, third, ha]
  split
  · next e =>
    subst e
    split
    · rfl
    congr 1 <;> grind
  rfl

theorem smulBits_eq (ha : E.a = 0) (P : E.Point) (j k : Nat) (hk : k < 2^j) :
    Pt.smulBits P.val k j = (mul k P).val := by
  induction j generalizing k with
  | zero =>
    have : k = 0 := by simp at hk; omega
    subst k; rfl
  | succ j ih =>
    rw [Nat.pow_succ] at hk
    rw [Pt.smulBits, ih _ (by omega), bit_mul k P]
    simp only [← plus_a0 ha]
    split
    · rfl
    · rw [add_zero]; rfl

theorem smul_eq (ha : E.a = 0) (P : E.Point) (k : Nat) :
    Pt.smul k P.val = (mul k P).val :=
  smulBits_eq ha P _ _ (Nat.lt_log2_self)

end Dsig.Curves.Chord.Model
