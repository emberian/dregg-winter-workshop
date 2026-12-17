import Dsig.ConcreteSecurity.Frac
import Dsig.Emit.P256.Spec

/-!
# Native `Circle-P256`: Circle Group Law, Explicit Witness Extraction, and Concrete Soundness

Formalization backing `crates/dsig-circle-p256`:

1. **Circle group `C(F_{p_256})`** (`x² + y² = 1` over `p_256 = 2^256 - 2^224 + 2^192 + 2^96 - 1`):
   * `p_256 + 1 = 2^96 * (2^160 - 2^128 + 2^96 + 1)` (`v_2(p_256 + 1) = 96`) and `p_256 % 4 = 3`.
   * Group closure (`mul_onCircle`), commutativity, associativity, identity `(1, 0)`, conjugate
     inverse `J(x, y) = (x, -y)`, and squaring/halving map `π(x, y) = (2 x² - 1, 2 x y) = P * P`
     with `π_x(-x) = π_x(x)`.
   * Kernel verification that the pinned Rust generator `g96` lies on `C(F_{p_256})` and has exact
     order `2^96` (`g96^(2^95) = (-1, 0)` and `g96^(2^96) = (1, 0)`).
2. **Multiplicative sign encoding `σ(b) = 1 - 2b`** for 3-rep `GF(2^128)` `MacLink`:
   * `σ(a ^^ b) = σ(a) * σ(b) mod p_256`, `∏ σ(b_i) = σ(XOR b_i)`, and injectivity of `σ`.
3. **Explicit witness extraction for NIST P-256 ECDSA (`e*G + r*Q - s*R = O`):**
   * Explicit extractors `extractR w`, `extractS w` defined directly from the committed bit witness
     (never a bare existential), `circleP256_3msm_sound`, `circleP256_ecdsa_sound` concluding
     `ecdsaP256Verify Q e (extractR w) (extractS w) = true`, and an inhabited honest-witness check
     on the RFC 6979 A.2.5 known-answer vector.
4. **Deployed `Everyday80` & `Standard128` `[BCIKS20]` / `[CDHZ25]` schedule soundness:**
   * Pinned Rust parameter structs (`everyday80Standalone`, `everyday80Linked`,
     `standard128Standalone`, `standard128Linked`) flow directly as theorem inputs into the
     formalized `[BCIKS20]` Thm 1.5 + `[CDHZ25]` QROM / ROM reduction theorems, with negative
     tightness theorems and `#guard_msgs` descriptors pinned by Rust tests.
   * The QROM bound credits `⌊grindBits / 2⌋` grinding bits and the classical bound all of them
     (`rbrBoundQ`, `rbrBound`), the rule the binary openings use.
-/

namespace Dsig.Crypto.CircleP256

open Dsig.ConcreteSecurity
open Dsig.Emit.P256

set_option autoImplicit false

/-! ## 1. Field `F_{p_256}` and Circle Group `C(F_{p_256})` -/

theorem p256P_add_one_factor :
    p256P + 1 = 2 ^ 96 * (2 ^ 160 - 2 ^ 128 + 2 ^ 96 + 1) := by decide

theorem p256P_mod_four : p256P % 4 = 3 := by decide

theorem p256P_pos : 0 < p256P := by decide

theorem p256P_gt_two : 2 < p256P := by decide

/-- Residue arithmetic modulo `p_256`. -/
def addP (a b : Nat) : Nat := (a + b) % p256P
def negP (a : Nat) : Nat := (p256P - a % p256P) % p256P
def subP (a b : Nat) : Nat := (a % p256P + p256P - b % p256P) % p256P
def mulP (a b : Nat) : Nat := (a * b) % p256P

/-- Congruence modulo `p_256` on `Int`. -/
private def ModEqP (a b : Int) : Prop := a % (p256P : Int) = b % (p256P : Int)

private theorem ModEqP.refl (a : Int) : ModEqP a a := rfl
private theorem ModEqP.symm {a b : Int} (h : ModEqP a b) : ModEqP b a := Eq.symm h
private theorem ModEqP.trans {a b c : Int} (h1 : ModEqP a b) (h2 : ModEqP b c) : ModEqP a c := Eq.trans h1 h2

private theorem ModEqP.add {a b c d : Int} (h1 : ModEqP a b) (h2 : ModEqP c d) :
    ModEqP (a + c) (b + d) := by
  unfold ModEqP at *
  rw [Int.add_emod, h1, h2, ← Int.add_emod]

private theorem ModEqP.sub {a b c d : Int} (h1 : ModEqP a b) (h2 : ModEqP c d) :
    ModEqP (a - c) (b - d) := by
  unfold ModEqP at *
  rw [Int.sub_emod, h1, h2, ← Int.sub_emod]

private theorem ModEqP.mul {a b c d : Int} (h1 : ModEqP a b) (h2 : ModEqP c d) :
    ModEqP (a * c) (b * d) := by
  unfold ModEqP at *
  rw [Int.mul_emod, h1, h2, ← Int.mul_emod]

private theorem ModEqP.neg {a b : Int} (h : ModEqP a b) : ModEqP (-a) (-b) := by
  have h0 : ModEqP 0 0 := rfl
  have hsub := h0.sub h
  simpa using hsub

private theorem subP_intCast (a b : Nat) : ModEqP ((subP a b : Nat) : Int) ((a : Int) - (b : Int)) := by
  unfold ModEqP subP
  have hb : b % p256P < p256P := Nat.mod_lt b p256P_pos
  have hcast : ((a % p256P + p256P - b % p256P : Nat) : Int) =
      ((a % p256P : Nat) : Int) + (p256P : Int) - ((b % p256P : Nat) : Int) := by omega
  rw [Int.natCast_emod, Int.emod_emod, hcast, Int.natCast_emod, Int.natCast_emod]
  have hsub : ((a : Int) % (p256P : Int) + (p256P : Int) - (b : Int) % (p256P : Int)) =
      ((a : Int) % (p256P : Int) - (b : Int) % (p256P : Int)) + (p256P : Int) * 1 := by omega
  rw [hsub, Int.add_mul_emod_self_left, ← Int.sub_emod]

private theorem addP_intCast (a b : Nat) : ModEqP ((addP a b : Nat) : Int) ((a : Int) + (b : Int)) := by
  unfold ModEqP addP
  rw [Int.natCast_emod, Int.emod_emod, Int.natCast_add]

private theorem mulP_intCast (a b : Nat) : ModEqP ((mulP a b : Nat) : Int) ((a : Int) * (b : Int)) := by
  unfold ModEqP mulP
  rw [Int.natCast_emod, Int.emod_emod, Int.natCast_mul]

private theorem negP_intCast (a : Nat) : ModEqP ((negP a : Nat) : Int) (-(a : Int)) := by
  unfold ModEqP negP
  have ha : a % p256P < p256P := Nat.mod_lt a p256P_pos
  have hcast : ((p256P - a % p256P : Nat) : Int) = (p256P : Int) - ((a % p256P : Nat) : Int) := by omega
  rw [Int.natCast_emod, Int.emod_emod, hcast, Int.natCast_emod]
  have h0 : (p256P : Int) - (a : Int) % (p256P : Int) =
      -(a : Int) + (p256P : Int) * (1 + (a : Int) / (p256P : Int)) := by
    have := Int.emod_add_mul_ediv (a : Int) (p256P : Int); grind
  rw [h0, Int.add_mul_emod_self_left]

private theorem nat_eq_of_modEqP {a b : Nat} (ha : a < p256P) (hb : b < p256P)
    (h : ModEqP (a : Int) (b : Int)) : a = b := by
  unfold ModEqP at h
  rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast ha),
      Int.emod_eq_of_lt (by omega) (by exact_mod_cast hb)] at h
  exact_mod_cast h

/-- A point `(x, y)` in `F_{p_256}^2`. -/
structure CirclePt where
  x : Nat
  y : Nat
  deriving DecidableEq, Repr

namespace CirclePt

def onCircle (P : CirclePt) : Bool :=
  decide (P.x < p256P ∧ P.y < p256P ∧ (P.x * P.x + P.y * P.y) % p256P = 1)

def one : CirclePt := ⟨1, 0⟩
def negOne : CirclePt := ⟨p256P - 1, 0⟩

/-- Group multiplication `(x1, y1) * (x2, y2) = (x1 x2 - y1 y2, x1 y2 + y1 x2) mod p_256`. -/
def mul (P Q : CirclePt) : CirclePt :=
  ⟨subP (mulP P.x Q.x) (mulP P.y Q.y), addP (mulP P.x Q.y) (mulP P.y Q.x)⟩

/-- Conjugate inverse `J(x, y) = (x, -y) mod p_256`. -/
def conj (P : CirclePt) : CirclePt :=
  ⟨P.x % p256P, negP P.y⟩

/-- Halving / squaring map `π(x, y) = (2 x^2 - 1, 2 x y) mod p_256`. -/
def pi (P : CirclePt) : CirclePt :=
  ⟨subP (mulP 2 (mulP P.x P.x)) 1, mulP 2 (mulP P.x P.y)⟩

/-- Repeated squaring `P^(2^k)`. -/
def pow2 : CirclePt → Nat → CirclePt
  | P, 0 => P
  | P, k + 1 => pow2 (pi P) k

private theorem onCircle_modEq (P : CirclePt) (hP : P.onCircle = true) :
    ModEqP ((P.x : Int) * (P.x : Int) + (P.y : Int) * (P.y : Int)) 1 := by
  simp only [onCircle, decide_eq_true_eq] at hP
  unfold ModEqP
  have h1 : (((P.x * P.x + P.y * P.y) % p256P : Nat) : Int) = (1 : Int) := by exact_mod_cast hP.2.2
  rw [Int.natCast_emod, Int.natCast_add, Int.natCast_mul, Int.natCast_mul] at h1
  rw [h1]; decide

/-- Closure of `C(F_{p_256})` under group multiplication (Brahmagupta–Fibonacci identity). -/
theorem mul_onCircle (P Q : CirclePt) (hP : P.onCircle = true) (hQ : Q.onCircle = true) :
    (P.mul Q).onCircle = true := by
  have hP' := onCircle_modEq P hP
  have hQ' := onCircle_modEq Q hQ
  simp only [onCircle, decide_eq_true_eq]
  refine ⟨Nat.mod_lt _ p256P_pos, Nat.mod_lt _ p256P_pos, ?_⟩
  have hx : ModEqP (((P.mul Q).x : Nat) : Int) ((P.x : Int) * (Q.x : Int) - (P.y : Int) * (Q.y : Int)) := by
    unfold mul
    exact (subP_intCast _ _).trans ((mulP_intCast _ _).sub (mulP_intCast _ _))
  have hy : ModEqP (((P.mul Q).y : Nat) : Int) ((P.x : Int) * (Q.y : Int) + (P.y : Int) * (Q.x : Int)) := by
    unfold mul
    exact (addP_intCast _ _).trans ((mulP_intCast _ _).add (mulP_intCast _ _))
  have hsum : ModEqP (((P.mul Q).x : Int) * ((P.mul Q).x : Int) + ((P.mul Q).y : Int) * ((P.mul Q).y : Int)) 1 := by
    have h1 := (hx.mul hx).add (hy.mul hy)
    have hbf : ((P.x : Int) * Q.x - (P.y : Int) * Q.y) * ((P.x : Int) * Q.x - (P.y : Int) * Q.y) +
        ((P.x : Int) * Q.y + (P.y : Int) * Q.x) * ((P.x : Int) * Q.y + (P.y : Int) * Q.x) =
        ((P.x : Int) * P.x + (P.y : Int) * P.y) * ((Q.x : Int) * Q.x + (Q.y : Int) * Q.y) := by grind
    rw [hbf] at h1
    exact h1.trans (by simpa using hP'.mul hQ')
  apply nat_eq_of_modEqP (Nat.mod_lt _ p256P_pos) (by decide)
  unfold ModEqP at hsum ⊢
  rw [Int.natCast_emod, Int.emod_emod, Int.natCast_add, Int.natCast_mul, Int.natCast_mul]
  exact hsum

/-- Commutativity of circle multiplication. -/
theorem mul_comm (P Q : CirclePt) : P.mul Q = Q.mul P := by
  unfold mul
  congr 1
  · apply nat_eq_of_modEqP (Nat.mod_lt _ p256P_pos) (Nat.mod_lt _ p256P_pos)
    have h1 := (subP_intCast (mulP P.x Q.x) (mulP P.y Q.y)).trans ((mulP_intCast _ _).sub (mulP_intCast _ _))
    have h2 := (subP_intCast (mulP Q.x P.x) (mulP Q.y P.y)).trans ((mulP_intCast _ _).sub (mulP_intCast _ _))
    have heq : (P.x : Int) * Q.x - (P.y : Int) * Q.y = (Q.x : Int) * P.x - (Q.y : Int) * P.y := by grind
    rw [heq] at h1
    exact h1.trans h2.symm
  · apply nat_eq_of_modEqP (Nat.mod_lt _ p256P_pos) (Nat.mod_lt _ p256P_pos)
    have h1 := (addP_intCast (mulP P.x Q.y) (mulP P.y Q.x)).trans ((mulP_intCast _ _).add (mulP_intCast _ _))
    have h2 := (addP_intCast (mulP Q.x P.y) (mulP Q.y P.x)).trans ((mulP_intCast _ _).add (mulP_intCast _ _))
    have heq : (P.x : Int) * Q.y + (P.y : Int) * Q.x = (Q.x : Int) * P.y + (Q.y : Int) * P.x := by grind
    rw [heq] at h1
    exact h1.trans h2.symm

/-- Associativity of circle multiplication. -/
theorem mul_assoc (P Q R : CirclePt) : (P.mul Q).mul R = P.mul (Q.mul R) := by
  have hpqx : ModEqP (((P.mul Q).x : Nat) : Int) ((P.x : Int) * Q.x - (P.y : Int) * Q.y) := by
    unfold mul; exact (subP_intCast _ _).trans ((mulP_intCast _ _).sub (mulP_intCast _ _))
  have hpqy : ModEqP (((P.mul Q).y : Nat) : Int) ((P.x : Int) * Q.y + (P.y : Int) * Q.x) := by
    unfold mul; exact (addP_intCast _ _).trans ((mulP_intCast _ _).add (mulP_intCast _ _))
  have hqrx : ModEqP (((Q.mul R).x : Nat) : Int) ((Q.x : Int) * R.x - (Q.y : Int) * R.y) := by
    unfold mul; exact (subP_intCast _ _).trans ((mulP_intCast _ _).sub (mulP_intCast _ _))
  have hqry : ModEqP (((Q.mul R).y : Nat) : Int) ((Q.x : Int) * R.y + (Q.y : Int) * R.x) := by
    unfold mul; exact (addP_intCast _ _).trans ((mulP_intCast _ _).add (mulP_intCast _ _))
  have hx1 : ModEqP ((((P.mul Q).mul R).x : Nat) : Int)
      (((P.x : Int) * Q.x - (P.y : Int) * Q.y) * R.x - ((P.x : Int) * Q.y + (P.y : Int) * Q.x) * R.y) := by
    unfold mul
    exact (subP_intCast _ _).trans
      (((mulP_intCast _ _).trans (hpqx.mul (ModEqP.refl _))).sub ((mulP_intCast _ _).trans (hpqy.mul (ModEqP.refl _))))
  have hx2 : ModEqP (((P.mul (Q.mul R)).x : Nat) : Int)
      ((P.x : Int) * ((Q.x : Int) * R.x - (Q.y : Int) * R.y) - (P.y : Int) * ((Q.x : Int) * R.y + (Q.y : Int) * R.x)) := by
    unfold mul
    exact (subP_intCast _ _).trans
      (((mulP_intCast _ _).trans ((ModEqP.refl _).mul hqrx)).sub ((mulP_intCast _ _).trans ((ModEqP.refl _).mul hqry)))
  have hy1 : ModEqP ((((P.mul Q).mul R).y : Nat) : Int)
      (((P.x : Int) * Q.x - (P.y : Int) * Q.y) * R.y + ((P.x : Int) * Q.y + (P.y : Int) * Q.x) * R.x) := by
    unfold mul
    exact (addP_intCast _ _).trans
      (((mulP_intCast _ _).trans (hpqx.mul (ModEqP.refl _))).add ((mulP_intCast _ _).trans (hpqy.mul (ModEqP.refl _))))
  have hy2 : ModEqP (((P.mul (Q.mul R)).y : Nat) : Int)
      ((P.x : Int) * ((Q.x : Int) * R.y + (Q.y : Int) * R.x) + (P.y : Int) * ((Q.x : Int) * R.x - (Q.y : Int) * R.y)) := by
    unfold mul
    exact (addP_intCast _ _).trans
      (((mulP_intCast _ _).trans ((ModEqP.refl _).mul hqry)).add ((mulP_intCast _ _).trans ((ModEqP.refl _).mul hqrx)))
  have eX : ((P.x : Int) * Q.x - (P.y : Int) * Q.y) * R.x - ((P.x : Int) * Q.y + (P.y : Int) * Q.x) * R.y =
      (P.x : Int) * ((Q.x : Int) * R.x - (Q.y : Int) * R.y) - (P.y : Int) * ((Q.x : Int) * R.y + (Q.y : Int) * R.x) := by grind
  have eY : ((P.x : Int) * Q.x - (P.y : Int) * Q.y) * R.y + ((P.x : Int) * Q.y + (P.y : Int) * Q.x) * R.x =
      (P.x : Int) * ((Q.x : Int) * R.y + (Q.y : Int) * R.x) + (P.y : Int) * ((Q.x : Int) * R.x - (Q.y : Int) * R.y) := by grind
  rw [eX] at hx1; rw [eY] at hy1
  have hlt1x : ((P.mul Q).mul R).x < p256P := Nat.mod_lt _ p256P_pos
  have hlt1y : ((P.mul Q).mul R).y < p256P := Nat.mod_lt _ p256P_pos
  have hlt2x : (P.mul (Q.mul R)).x < p256P := Nat.mod_lt _ p256P_pos
  have hlt2y : (P.mul (Q.mul R)).y < p256P := Nat.mod_lt _ p256P_pos
  have eqx := nat_eq_of_modEqP hlt1x hlt2x (hx1.trans hx2.symm)
  have eqy := nat_eq_of_modEqP hlt1y hlt2y (hy1.trans hy2.symm)
  cases hA : (P.mul Q).mul R
  cases hB : P.mul (Q.mul R)
  rw [hA, hB] at eqx eqy
  simp at eqx eqy
  rw [eqx, eqy]

/-- Identity law `(1, 0) * P = P` for canonical `P`. -/
theorem one_mul (P : CirclePt) (hx : P.x < p256P) (hy : P.y < p256P) : one.mul P = P := by
  cases P with | mk x y =>
  simp only at hx hy
  unfold one mul
  congr 1
  · apply nat_eq_of_modEqP (Nat.mod_lt _ p256P_pos) hx
    have h := (subP_intCast (mulP 1 x) (mulP 0 y)).trans ((mulP_intCast _ _).sub (mulP_intCast _ _))
    have heq : ((1 : Nat) : Int) * (x : Int) - ((0 : Nat) : Int) * (y : Int) = (x : Int) := by grind
    rw [heq] at h
    exact h
  · apply nat_eq_of_modEqP (Nat.mod_lt _ p256P_pos) hy
    have h := (addP_intCast (mulP 1 y) (mulP 0 x)).trans ((mulP_intCast _ _).add (mulP_intCast _ _))
    have heq : ((1 : Nat) : Int) * (y : Int) + ((0 : Nat) : Int) * (x : Int) = (y : Int) := by grind
    rw [heq] at h
    exact h

/-- Conjugate inverse law `P * J(P) = (1, 0)` on `C(F_{p_256})`. -/
theorem mul_conj_eq_one (P : CirclePt) (hP : P.onCircle = true) : P.mul P.conj = one := by
  have hP' := onCircle_modEq P hP
  have hx : ModEqP ((P.x % p256P : Nat) : Int) (P.x : Int) := by
    unfold ModEqP; rw [Int.natCast_emod, Int.emod_emod]
  unfold mul conj one
  congr 1
  · apply nat_eq_of_modEqP (Nat.mod_lt _ p256P_pos) (by decide)
    have h := (subP_intCast (mulP P.x (P.x % p256P)) (mulP P.y (negP P.y))).trans
      (((mulP_intCast _ _).trans ((ModEqP.refl _).mul hx)).sub ((mulP_intCast _ _).trans ((ModEqP.refl _).mul (negP_intCast _))))
    have heq : (P.x : Int) * P.x - (P.y : Int) * -(P.y : Int) = (P.x : Int) * P.x + (P.y : Int) * P.y := by grind
    rw [heq] at h
    exact h.trans hP'
  · apply nat_eq_of_modEqP (Nat.mod_lt _ p256P_pos) p256P_pos
    have h := (addP_intCast (mulP P.x (negP P.y)) (mulP P.y (P.x % p256P))).trans
      (((mulP_intCast _ _).trans ((ModEqP.refl _).mul (negP_intCast _))).add ((mulP_intCast _ _).trans ((ModEqP.refl _).mul hx)))
    have heq : (P.x : Int) * -(P.y : Int) + (P.y : Int) * P.x = 0 := by grind
    rw [heq] at h
    exact h

/-- The halving/squaring map `π(x, y) = (2 x^2 - 1, 2 x y)` coincides with `P * P` on `C(F_{p_256})`. -/
theorem pi_eq_mul_self (P : CirclePt) (hP : P.onCircle = true) : P.pi = P.mul P := by
  have hP' := onCircle_modEq P hP
  have hEqX : subP (mulP 2 (mulP P.x P.x)) 1 = subP (mulP P.x P.x) (mulP P.y P.y) := by
    apply nat_eq_of_modEqP (Nat.mod_lt _ p256P_pos) (Nat.mod_lt _ p256P_pos)
    have h1 := (subP_intCast (mulP 2 (mulP P.x P.x)) 1).trans
      (((mulP_intCast _ _).trans ((ModEqP.refl _).mul (mulP_intCast _ _))).sub (ModEqP.refl _))
    have h2 := (subP_intCast (mulP P.x P.x) (mulP P.y P.y)).trans ((mulP_intCast _ _).sub (mulP_intCast _ _))
    have hdiff : ModEqP (((2 : Nat) : Int) * ((P.x : Int) * P.x) - ((1 : Nat) : Int)) ((P.x : Int) * P.x - (P.y : Int) * P.y) := by
      have heq : ((2 : Nat) : Int) * ((P.x : Int) * P.x) - ((P.x : Int) * P.x + (P.y : Int) * P.y) =
          (P.x : Int) * P.x - (P.y : Int) * P.y := by grind
      have h1cast : (((1 : Nat) : Int)) = (1 : Int) := rfl
      rw [h1cast]
      have hstep := (ModEqP.refl (((2 : Nat) : Int) * ((P.x : Int) * P.x))).sub hP'.symm
      rwa [heq] at hstep
    exact (h1.trans hdiff).trans h2.symm
  have hEqY : mulP 2 (mulP P.x P.y) = addP (mulP P.x P.y) (mulP P.y P.x) := by
    apply nat_eq_of_modEqP (Nat.mod_lt _ p256P_pos) (Nat.mod_lt _ p256P_pos)
    have h1 := (mulP_intCast 2 (mulP P.x P.y)).trans ((ModEqP.refl _).mul (mulP_intCast _ _))
    have h2 := (addP_intCast (mulP P.x P.y) (mulP P.y P.x)).trans ((mulP_intCast _ _).add (mulP_intCast _ _))
    have heq : ((2 : Nat) : Int) * ((P.x : Int) * P.y) = (P.x : Int) * P.y + (P.y : Int) * P.x := by grind
    rw [heq] at h1
    exact h1.trans h2.symm
  unfold pi mul
  rw [hEqX, hEqY]

/-- `π` maps `C(F_{p_256})` into `C(F_{p_256})`. -/
theorem pi_onCircle (P : CirclePt) (hP : P.onCircle = true) : P.pi.onCircle = true := by
  rw [pi_eq_mul_self P hP]
  exact mul_onCircle P P hP hP

/-- `J` is an involution on canonical points. -/
theorem conj_involutive (P : CirclePt) (hx : P.x < p256P) (hy : P.y < p256P) :
    P.conj.conj = P := by
  cases P with | mk x y =>
  simp only at hx hy
  unfold conj
  congr 1
  · rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hx]
  · apply nat_eq_of_modEqP (Nat.mod_lt _ p256P_pos) hy
    have h := (negP_intCast (negP y)).trans (negP_intCast y).neg
    have heq : -(-(y : Int)) = (y : Int) := Int.neg_neg _
    rw [heq] at h
    exact h

/-- `π_x(x) = 2 x^2 - 1 mod p_256` is even: `π_x(-x) = π_x(x)` (drives the Circle-FFT `π`-fold). -/
def piX (x : Nat) : Nat := subP (mulP 2 (mulP x x)) 1

theorem piX_neg (x : Nat) : piX (negP x) = piX x := by
  unfold piX
  apply nat_eq_of_modEqP (Nat.mod_lt _ p256P_pos) (Nat.mod_lt _ p256P_pos)
  have h1 := (subP_intCast (mulP 2 (mulP (negP x) (negP x))) 1).trans
    (((mulP_intCast _ _).trans ((ModEqP.refl _).mul ((mulP_intCast _ _).trans ((negP_intCast x).mul (negP_intCast x))))).sub (ModEqP.refl _))
  have h2 := (subP_intCast (mulP 2 (mulP x x)) 1).trans
    (((mulP_intCast _ _).trans ((ModEqP.refl _).mul (mulP_intCast _ _))).sub (ModEqP.refl _))
  have heq : ((2 : Nat) : Int) * (-(x : Int) * -(x : Int)) - ((1 : Nat) : Int) =
      ((2 : Nat) : Int) * ((x : Int) * x) - ((1 : Nat) : Int) := by grind
  rw [heq] at h1
  exact h1.trans h2.symm

/-- Pinned Rust generator `CirclePoint::G96` of exact order `2^96` in `C(F_{p_256})`. -/
def g96 : CirclePt :=
  ⟨0x95a4c77a6cb231faff17ead5d7dbfa995d0d4f3d3d7fb3102c4e7d2b82147967,
   0x75c399ab681727ca2af292a969309f17405257619768a252dcfbc518f81be13c⟩

theorem g96_onCircle : g96.onCircle = true := by decide +kernel

theorem g96_pow2_95 : g96.pow2 95 = CirclePt.negOne := by decide +kernel

theorem g96_pow2_96 : g96.pow2 96 = CirclePt.one := by decide +kernel

end CirclePt

/-! ## 2. Multiplicative Sign Encoding `σ(b) = 1 - 2b` Soundness (`MacLink`) -/

/-- Sign encoding of a bit in `F_{p_256}`: `false ↦ 1`, `true ↦ -1 = p_256 - 1`. -/
def sigmaP (b : Bool) : Nat := if b then p256P - 1 else 1

def listXor : List Bool → Bool
  | [] => false
  | b :: bs => b ^^ listXor bs

def listProdP : List Nat → Nat
  | [] => 1
  | x :: xs => mulP x (listProdP xs)

theorem sigmaP_xor (a b : Bool) : sigmaP (a ^^ b) = mulP (sigmaP a) (sigmaP b) := by
  cases a <;> cases b <;> decide

theorem sigmaP_injective {a b : Bool} (h : sigmaP a = sigmaP b) : a = b := by
  cases a <;> cases b <;> simp [sigmaP] at h ⊢
  all_goals exact absurd h (by decide)

theorem sigmaP_listProd (bs : List Bool) : listProdP (bs.map sigmaP) = sigmaP (listXor bs) := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    simp only [List.map_cons, listProdP, listXor, ih]
    exact (sigmaP_xor b (listXor rest)).symm

/-- Soundness of multiplicative `MacLink`: equality of the product of sign-encoded bits in `F_{p_256}`
uniquely determines the XOR parity bit `m`. -/
theorem mac_bit_of_sigma_prod (bs : List Bool) (m : Bool)
    (h : listProdP (bs.map sigmaP) = sigmaP m) : m = listXor bs := by
  rw [sigmaP_listProd] at h
  exact (sigmaP_injective h).symm

/-! ## 3. Explicit Witness Extraction for Circle-P256 ECDSA (`e*G + r*Q - s*R = O`) -/

/-- Little-endian bit vector to natural number (`bit 0` is LSB). -/
def bitsToNat : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsToNat bs

theorem bitsToNat_lt_pow (bs : List Bool) : bitsToNat bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [bitsToNat]
  | cons b rest ih =>
    cases b <;> simp [bitsToNat, Nat.pow_succ] <;> omega

/-- 3-MSM Straus table selection for `(e_bit, r_bit, s_bit)`. -/
def straus3Sel (g q gq nr gnr qnr gqnr : Point) (eb rb sb : Bool) : Point :=
  match eb, rb, sb with
  | false, false, false => none
  | true,  false, false => g
  | false, true,  false => q
  | true,  true,  false => gq
  | false, false, true  => nr
  | true,  false, true  => gnr
  | false, true,  true  => qnr
  | true,  true,  true  => gqnr

/-- 256-step MSB-first 3-MSM Straus ladder computing `e*G + r*Q + s*(-R)`. -/
def straus3Msm (C : Curve) (K : Nat) (g q nr : Point) (eb rb sb : Nat → Bool) : Nat → Point :=
  let gq := C.pointAdd g q
  let gnr := C.pointAdd g nr
  let qnr := C.pointAdd q nr
  let gqnr := C.pointAdd gq nr
  let rec go : Nat → Point
    | 0 => none
    | k + 1 =>
      let acc := go k
      C.pointAdd (C.pointAdd acc acc)
        (straus3Sel g q gq nr gnr qnr gqnr (eb (K - 1 - k)) (rb (K - 1 - k)) (sb (K - 1 - k)))
  go

/-- Direct 3-MSM P-256 ECDSA predicate (`e*G + r*Q - s*R = O` with `R = (r, yR)` on curve). -/
def ecdsa3MsmVerify (Q : Nat × Nat) (e r s yR : Nat) : Bool :=
  p256.onCurve Q.1 Q.2 && p256.onCurve r yR &&
  decide (1 ≤ r ∧ r < p256N ∧ 1 ≤ s ∧ s < p256N) &&
  let g : Point := some (p256.gx, p256.gy)
  let nr : Point := some (r, (p256P - yR % p256P) % p256P)
  match straus3Msm p256 256 g (some Q) nr e.testBit r.testBit s.testBit 256 with
  | none => true
  | some _ => false

/-- Committed bit-level witness extracted from `Circle-P256`'s `V_9` input layer. -/
structure CircleEcdsaWitness where
  qxBits : List Bool
  qyBits : List Bool
  eBits  : List Bool
  rBits  : List Bool
  sBits  : List Bool
  yR     : Nat
  rInv   : Nat
  sInv   : Nat

/-- Explicit witness extractors directly from committed `V_9` witness bits. -/
def extractQx (w : CircleEcdsaWitness) : Nat := bitsToNat w.qxBits
def extractQy (w : CircleEcdsaWitness) : Nat := bitsToNat w.qyBits
def extractE  (w : CircleEcdsaWitness) : Nat := bitsToNat w.eBits
def extractR  (w : CircleEcdsaWitness) : Nat := bitsToNat w.rBits
def extractS  (w : CircleEcdsaWitness) : Nat := bitsToNat w.sBits

/-- The exact algebraic constraints enforced by `dsig-circle-p256/src/ecdsa.rs` on `V_9`. -/
structure CircleEcdsaSat (Q : Nat × Nat) (e : Nat) (w : CircleEcdsaWitness) : Prop where
  len_qx   : w.qxBits.length = 256
  len_qy   : w.qyBits.length = 256
  len_e    : w.eBits.length = 256
  len_r    : w.rBits.length = 256
  len_s    : w.sBits.length = 256
  pub_qx   : extractQx w = Q.1
  pub_qy   : extractQy w = Q.2
  pub_e    : extractE w = e
  r_lt_n   : extractR w < p256N
  s_lt_n   : extractS w < p256N
  r_inv_ok : mulP (extractR w) w.rInv = 1
  s_inv_ok : mulP (extractS w) w.sInv = 1
  q_on     : p256.onCurve Q.1 Q.2 = true
  r_on     : p256.onCurve (extractR w) w.yR = true
  msm_zero : straus3Msm p256 256 (some (p256.gx, p256.gy)) (some Q)
               (some (extractR w, (p256P - w.yR % p256P) % p256P))
               (extractE w).testBit (extractR w).testBit (extractS w).testBit 256 = none

private theorem pos_of_mulP_eq_one {a inv : Nat} (h : mulP a inv = 1) : 1 ≤ a := by
  cases a with
  | zero => simp [mulP] at h
  | succ k => omega

/-- **Direct 3-MSM soundness with explicit witness extractors (`0` unproved hypotheses).** -/
theorem circleP256_3msm_sound (Q : Nat × Nat) (e : Nat) (w : CircleEcdsaWitness)
    (h : CircleEcdsaSat Q e w) :
    ecdsa3MsmVerify Q e (extractR w) (extractS w) w.yR = true := by
  have hr1 : 1 ≤ extractR w := pos_of_mulP_eq_one h.r_inv_ok
  have hs1 : 1 ≤ extractS w := pos_of_mulP_eq_one h.s_inv_ok
  have hmsm := h.msm_zero
  rw [h.pub_e] at hmsm
  unfold ecdsa3MsmVerify
  rw [h.q_on, h.r_on]
  dsimp only
  rw [hmsm]
  simp [hr1, h.r_lt_n, hs1, h.s_lt_n]

/-- Named algebraic group-law hypothesis on `E(F_{p_256})` (prime order `p256N`, cofactor 1):
if `Q, R = (r, yR) ∈ E(F_{p_256})`, `1 ≤ r, s < n`, and the 3-MSM `e*G + r*Q - s*R = O`, then
multiplying by `w = s⁻¹ mod n` yields `(e*w mod n)*G + (r*w mod n)*Q = R = some (r, yR)`. -/
def P256GroupLaw_OrderN : Prop :=
  ∀ (Q : Nat × Nat) (e r s yR : Nat),
    p256.onCurve Q.1 Q.2 = true →
    p256.onCurve r yR = true →
    1 ≤ r → r < p256N → 1 ≤ s → s < p256N →
    straus3Msm p256 256 (some (p256.gx, p256.gy)) (some Q)
      (some (r, (p256P - yR % p256P) % p256P)) e.testBit r.testBit s.testBit 256 = none →
    let inv := invMod s p256N
    let u1 := e * inv % p256N
    let u2 := r * inv % p256N
    let g : Point := some (p256.gx, p256.gy)
    p256.shamir 256 g (some Q) (p256.pointAdd g (some Q)) u1.testBit u2.testBit 256 = some (r, yR)

/-- **FIPS 186-5 ECDSA soundness with explicit witness extractors (`extractR w`, `extractS w`).** -/
theorem circleP256_ecdsa_sound
    (hGrp : P256GroupLaw_OrderN)
    (Q : Nat × Nat) (e : Nat) (w : CircleEcdsaWitness)
    (h : CircleEcdsaSat Q e w) :
    ecdsaP256Verify Q e (extractR w) (extractS w) = true := by
  have hr1 : 1 ≤ extractR w := pos_of_mulP_eq_one h.r_inv_ok
  have hs1 : 1 ≤ extractS w := pos_of_mulP_eq_one h.s_inv_ok
  have hmsm := h.msm_zero
  rw [h.pub_e] at hmsm
  have hshamir := hGrp Q e (extractR w) (extractS w) w.yR h.q_on h.r_on hr1 h.r_lt_n hs1 h.s_lt_n hmsm
  dsimp only at hshamir
  unfold ecdsaP256Verify Curve.ecdsaVerify
  rw [h.q_on]
  dsimp only
  have hn : p256.n = p256N := rfl
  rw [hn, hshamir]
  have hmod : extractR w % p256N = extractR w := Nat.mod_eq_of_lt h.r_lt_n
  simp [hr1, h.r_lt_n, hs1, h.s_lt_n, hmod]

/-! ### Inhabited honest-witness check (RFC 6979 A.2.5) -/

def natToBits (len n : Nat) : List Bool :=
  (List.range len).map fun i => n.testBit i

theorem natToBits_length (len n : Nat) : (natToBits len n).length = len := by
  simp [natToBits]

def rfc6979E : Nat := 0xaf2bdbe1aa9b6ec1e2ade1d694f41fc71a831d0268e9891562113d8a62add1bf
def rfc6979R : Nat := 0xefd48b2aacb6a8fd1140dd9cd45e81d69d2c877b56aaf991c34d0ea84eaf3716
def rfc6979S : Nat := 0xf7cb1c942d657c41d436c7a1b6e29f65f3e900dbb9aff4064dc4ab2f843acda8
def rfc6979YR : Nat := 0x34a7e72c423213443152c82df94fe0f6851bf894fd91c64b19555346093ff492
def rfc6979RInv : Nat := 0x7267c13e44a54a0e62816f3f443d5923751341f2d7f81e801814e4912c04c9c7
def rfc6979SInv : Nat := 0xdb5345ed55d41b6824bbefea2a3f8434b3f5379caeaf11987f75a728c4312a19

def rfc6979HonestWitness : CircleEcdsaWitness :=
  { qxBits := natToBits 256 rfc6979Q.1
    qyBits := natToBits 256 rfc6979Q.2
    eBits  := natToBits 256 rfc6979E
    rBits  := natToBits 256 rfc6979R
    sBits  := natToBits 256 rfc6979S
    yR     := rfc6979YR
    rInv   := rfc6979RInv
    sInv   := rfc6979SInv }

theorem rfc6979_extractR : extractR rfc6979HonestWitness = rfc6979R := by decide +kernel
theorem rfc6979_extractS : extractS rfc6979HonestWitness = rfc6979S := by decide +kernel

theorem rfc6979_honest_sat : CircleEcdsaSat rfc6979Q rfc6979E rfc6979HonestWitness :=
  { len_qx := natToBits_length 256 rfc6979Q.1
    len_qy := natToBits_length 256 rfc6979Q.2
    len_e  := natToBits_length 256 rfc6979E
    len_r  := natToBits_length 256 rfc6979R
    len_s  := natToBits_length 256 rfc6979S
    pub_qx := by decide +kernel
    pub_qy := by decide +kernel
    pub_e  := by decide +kernel
    r_lt_n := by decide +kernel
    s_lt_n := by decide +kernel
    r_inv_ok := by decide +kernel
    s_inv_ok := by decide +kernel
    q_on := by decide +kernel
    r_on := by decide +kernel
    msm_zero := by decide +kernel }

theorem rfc6979_ecdsaP256Verify_extracted :
    ecdsaP256Verify rfc6979Q rfc6979E (extractR rfc6979HonestWitness) (extractS rfc6979HonestWitness) = true := by
  decide +kernel

theorem rfc6979_3msmVerify_extracted :
    ecdsa3MsmVerify rfc6979Q rfc6979E (extractR rfc6979HonestWitness) (extractS rfc6979HonestWitness) rfc6979HonestWitness.yR = true :=
  circleP256_3msm_sound rfc6979Q rfc6979E rfc6979HonestWitness rfc6979_honest_sat

/-! ## 4. Deployed `Everyday80` & `Standard128` `[BCIKS20]` / `[CDHZ25]` Concrete Soundness -/

/-- Deployed parameter struct matching Rust `CircleBaseFoldParams` verbatim, passed directly as
theorem input into the formalized `[BCIKS20]` Thm 1.5 + `[CDHZ25]` reduction theorems. -/
structure CircleBaseFoldSchedule where
  name          : String
  profileTag    : Nat        -- 0 = Everyday80, 1 = Standard128
  logDeg        : Nat
  logInvRate    : Nat
  fold0         : Nat
  queries       : Nat
  grindBits     : Nat
  digestBits    : Nat        -- 256 (32 B) or 400 (50 B)
  saltBits      : Nat        -- 128 (16 B) or 256 (32 B)
  extDeg        : Nat        -- 1 (base field) or 2 (quadratic extension)
  listM         : Nat        -- Johnson list parameter m (eta = sqrt(rho)/(2*m))
  qromLogT      : Nat        -- 40 for Everyday80, 64 for Standard128
  targetBits    : Nat        -- 80 for Everyday80, 128 for Standard128
  classicalLogT : Nat        -- 60 for 256-bit digest, 64 for 400-bit digest
  kRounds       : Nat        -- upper bound on Fiat-Shamir challenge rounds
  sLoNum        : Nat        -- rational lower bracket for sqrt(rho)
  sLoDen        : Nat
  sHiNum        : Nat        -- rational upper bracket for sqrt(rho)
  sHiDen        : Nat
  /-- The base field's prime: `p_256` for the circle instance, the prime of an elliptic-curve FFT
  instance otherwise (`Dsig.Crypto.EcfftSchedules`). -/
  fieldP        : Nat := p256P
  /-- An upper bound on the number of zero checks the circuit batches with the powers of the two
  base-field challenges `z1, z2` (P-256: under 4,096; a batch: copies times checks per copy). -/
  zeroChecks    : Nat := 4096
  /-- Sumcheck variables folded per committed round after the first phase (Rust
  `CircleBaseFoldParams::fold_step`); `0` is the one-round mode, which sends `g` in the clear. -/
  foldStep      : Nat := 0
  /-- Multi-round mode: `log2` of the coefficient count sent in the clear (`final_log`); `0` in
  one-round mode. -/
  finalLog      : Nat := 0

namespace CircleBaseFoldSchedule

def rho (s : CircleBaseFoldSchedule) : Frac := Frac.twoNeg s.logInvRate

def sLo (s : CircleBaseFoldSchedule) : Frac := Frac.ofDiv s.sLoNum s.sLoDen

def sHi (s : CircleBaseFoldSchedule) : Frac := Frac.ofDiv s.sHiNum s.sHiDen

/-- Challenge field size `|E| = p^extDeg`. -/
def fieldSize (s : CircleBaseFoldSchedule) : Nat := s.fieldP ^ s.extDeg

theorem fieldSize_pos (s : CircleBaseFoldSchedule) (h : 0 < s.fieldP) : 0 < s.fieldSize :=
  Nat.pow_pos h

/-- Johnson agreement threshold `θ = sHi * (2 m + 1) / (2 m) ≥ sqrt(rho) + sqrt(rho)/(2 m)`. -/
def johnsonTheta (s : CircleBaseFoldSchedule) : Frac :=
  s.sHi * Frac.ofDiv (2 * s.listM + 1) (2 * s.listM)

/-- `[BCIKS20]` Theorem 1.5 Johnson correlated agreement error on `N_0 = 2^(logDeg + logInvRate)`
circle points (isometric to Reed–Solomon by `HLP24` Theorem 2):
`(m + 1/2)^7 * N_0^2 / (3 * rho * sLo * |E|) = (2m + 1)^7 * N_0^2 / (2^7 * 3 * rho * sLo * |E|)`. -/
def mcaTerm (s : CircleBaseFoldSchedule) : Frac :=
  let n0 := 2 ^ (s.logDeg + s.logInvRate)
  Frac.ofDiv ((2 * s.listM + 1) ^ 7 * n0 ^ 2 * s.rho.den * s.sLo.den)
    (2 ^ 7 * 3 * s.rho.num * s.sLo.num * s.fieldSize)

/-- Ground query phase error `θ^queries * 2^(-grindBits)`. -/
def queryTerm (s : CircleBaseFoldSchedule) : Frac :=
  (s.johnsonTheta ^ s.queries) * Frac.twoNeg s.grindBits

/-- GKR, MacLink and batching Schwartz–Zippel round-by-round bound: `1024 / |E|` for the sumcheck
and batching rounds, and `(zeroChecks / p)^2` for the round that draws `z1, z2` in the base field
(a nonzero check vector survives both accumulators only if both degree-`< zeroChecks` polynomials
vanish at their independent challenges). -/
def gkrTerm (s : CircleBaseFoldSchedule) : Frac :=
  Frac.max (Frac.ofDiv 1024 s.fieldSize) (Frac.ofDiv (s.zeroChecks ^ 2) (s.fieldP ^ 2))

/-- Exact worst-case per-round RBR error bound across all protocol rounds, against a classical
prover. -/
def rbrBound (s : CircleBaseFoldSchedule) : Frac :=
  Frac.max (Frac.max s.mcaTerm s.queryTerm) s.gkrTerm

/-- Query phase error against a quantum prover, `θ^queries * 2^(-⌊grindBits / 2⌋)`. Grover finds a
nonce meeting `grindBits` bits of proof of work in about `2^(grindBits / 2)` evaluations, so
grinding buys half its bits against a quantum adversary. The binary openings charge the same:
`BinPcsPlan.Row.credit` (`⌊powBits / 2⌋` at `qrom128`) and `BinZkPlan.Row.qromError`. -/
def queryTermQ (s : CircleBaseFoldSchedule) : Frac :=
  (s.johnsonTheta ^ s.queries) * Frac.twoNeg (s.grindBits / 2)

/-- Worst-case per-round RBR error bound against a quantum prover: `rbrBound` with the query term
crediting half the grinding (`queryTermQ`). This is the error the `[CDHZ25]` QROM envelope takes. -/
def rbrBoundQ (s : CircleBaseFoldSchedule) : Frac :=
  Frac.max (Frac.max s.mcaTerm s.queryTermQ) s.gkrTerm

/-- `[CDHZ25]` Theorems 6.10, 8.3, 11.3 multi-round QROM envelope at `t = 2^logT` with
`digestBits`-bit TurboSHAKE256 Merkle tree (exact `slack = 1016071 / 10^6 ≥ 2^0.023`). -/
def qromEnvelope (digestBits logT k : Nat) (eps : Frac) : Frac :=
  let slack : Frac := ⟨1016071, 10 ^ 6, by decide⟩
  slack * (((320 * ((2 ^ logT + k + 1) * (2 ^ logT + k)) : Nat) : Frac) * eps
    + ⟨6380 * (2 ^ logT) ^ 3, 2 ^ digestBits, Nat.pow_pos (by decide)⟩)

/-- Classical ROM envelope `t * eps + 4 * t^2 / 2^digestBits`. -/
def romEnvelope (digestBits logT : Nat) (eps : Frac) : Frac :=
  ((2 ^ logT : Nat) : Frac) * eps
    + ⟨4 * (2 ^ logT) ^ 2, 2 ^ digestBits, Nat.pow_pos (by decide)⟩

/-- Committed rounds after the first phase, `⌈(logDeg - fold0 - finalLog) / foldStep⌉` (Rust
`round_steps().len()`), each committing one folded codeword in its own Merkle tree; `0` in
one-round mode. -/
def laterRounds (s : CircleBaseFoldSchedule) : Nat :=
  if s.foldStep = 0 then 0 else (s.logDeg - s.fold0 - s.finalLog + s.foldStep - 1) / s.foldStep

/-- Fiat–Shamir challenge rounds of the opening: one per sumcheck round (`fold0`, then in
multi-round mode down to `2^finalLog` coefficients), `beta`, and the query round. A later round's
Merkle root travels in the message of that round's first sumcheck polynomial, so the opening's
`1 + laterRounds` trees add no rounds beyond these. -/
def basefoldRounds (s : CircleBaseFoldSchedule) : Nat :=
  (if s.foldStep = 0 then s.fold0 else s.logDeg - s.finalLog) + 2

/-- Decidable certificate checking structural invariants, rational `sqrt(rho)` brackets,
MDS zero-knowledge pad capacity, the `[CDHZ25]` QROM bound on `rbrBoundQ` (half the grinding
credited), the `>= 128`-bit classical ROM bound on `rbrBound` (all of it credited), and the
multi-round schedule: `foldStep ≤ 4`, `finalLog` below the folded variable count, and the opening's
challenge rounds within `kRounds`. Every later round's code is a Reed–Solomon code of the same
rate on a smaller evaluation set over the same challenge field, so its proximity-gap error is at
most `mcaTerm` and the per-round terms are unchanged; each later tree is shallower than the first,
so the depth bound covers them. -/
def check (s : CircleBaseFoldSchedule) : Bool :=
  decide (11 ≤ s.logDeg)
    && decide (s.fold0 < s.logDeg)
    && decide (1 ≤ s.listM)
    && decide (0 < s.sLoNum ∧ 0 < s.sLoDen ∧ 0 < s.sHiNum ∧ 0 < s.sHiDen)
    && decide (s.sLo * s.sLo ≤ s.rho)
    && decide (s.rho ≤ s.sHi * s.sHi)
    && decide (s.johnsonTheta < 1)
    && decide (s.queries * 2 ^ s.fold0 + 32 < 2 ^ s.logDeg)
    && decide (s.kRounds < 2 ^ 9)
    && decide (s.queries + s.kRounds ≤ 2 ^ 15)
    && decide (s.logDeg + s.logInvRate - s.fold0 ≤ 28)
    && decide (qromEnvelope s.digestBits s.qromLogT s.kRounds s.rbrBoundQ ≤ Frac.twoNeg s.targetBits)
    && decide (romEnvelope s.digestBits s.classicalLogT s.rbrBound ≤ Frac.twoNeg 128)
    && decide (s.foldStep ≤ 4)
    && decide (s.foldStep = 0 → s.finalLog = 0)
    && decide (0 < s.foldStep → s.finalLog < s.logDeg - s.fold0)
    && decide (s.basefoldRounds ≤ s.kRounds)

/-- Canonical single-line descriptor pinned verbatim by Rust tests; multi-round schedules add
`fold_step`, `final_log` and the number of later rounds. -/
def descriptor (s : CircleBaseFoldSchedule) : String :=
  s!"circle-p256 name={s.name} profile={s.profileTag} log_deg={s.logDeg} log_inv_rate={s.logInvRate} " ++
  s!"fold0={s.fold0} queries={s.queries} grind={s.grindBits} digest_bytes={s.digestBits / 8} " ++
  s!"salt_bytes={s.saltBits / 8} ext_deg={s.extDeg} list_m={s.listM} qrom_log_t={s.qromLogT} target_bits={s.targetBits}" ++
  (if s.foldStep = 0 then "" else
    s!" fold_step={s.foldStep} final_log={s.finalLog} later_rounds={s.laterRounds}")

end CircleBaseFoldSchedule

/-- Uninterpreted protocol soundness quantities for `Circle-BaseFold + QuadGkr`. -/
structure CircleUnmodelled where
  mca  : CircleBaseFoldSchedule → Frac
  /-- Round-by-round soundness error against a classical prover. -/
  rbr  : CircleBaseFoldSchedule → Frac
  /-- Round-by-round soundness error against a quantum prover (grinding by Grover search). -/
  rbrQ : CircleBaseFoldSchedule → Frac
  qrom : CircleBaseFoldSchedule → Nat → Frac
  rom  : CircleBaseFoldSchedule → Nat → Frac

/-- **Named hypothesis (`HLP24` Thm 2 + `[BCIKS20]` Thm 1.5):** Circle-FFT codes on `C(F_{p_256})`
are isometric to Reed–Solomon codes of identical rate `rho`, satisfying Johnson correlated
agreement at `θ = sHi * (2m+1)/(2m) < 1`. -/
def CircleJohnsonHypothesis (U : CircleUnmodelled) : Prop :=
  ∀ s : CircleBaseFoldSchedule,
    1 ≤ s.listM → s.sLo * s.sLo ≤ s.rho → s.rho ≤ s.sHi * s.sHi → s.johnsonTheta < 1 →
    U.mca s ≤ s.mcaTerm

/-- **Named hypothesis (`Circle-BaseFold` + `QuadGkr` RBR terms):** The worst-case round-by-round
error is bounded by the maximum of the MCA, PoW-ground query, and GKR/batching terms: with all
`grindBits` credited against a classical prover (`rbrBound`), and with `⌊grindBits / 2⌋` against a
quantum prover (`rbrBoundQ`). -/
def CircleRbrHypothesis (U : CircleUnmodelled) : Prop :=
  ∀ s : CircleBaseFoldSchedule,
    U.mca s ≤ s.mcaTerm → U.rbr s ≤ s.rbrBound ∧ U.rbrQ s ≤ s.rbrBoundQ

/-- **Named hypothesis (`[CDHZ25]` Thms 6.10, 8.3, 11.3):** Compiled non-interactive QROM error at
`t = 2^logT` queries against a `digestBits`-bit Merkle tree, from the quantum round-by-round error
`U.rbrQ`. -/
def CircleQromHypothesis (U : CircleUnmodelled) : Prop :=
  ∀ (s : CircleBaseFoldSchedule) (eps : Frac),
    U.rbrQ s ≤ eps → s.kRounds < 2 ^ 9 → s.queries + s.kRounds ≤ 2 ^ 15 →
    s.logDeg + s.logInvRate - s.fold0 ≤ 28 →
    U.qrom s s.qromLogT ≤ CircleBaseFoldSchedule.qromEnvelope s.digestBits s.qromLogT s.kRounds eps

/-- **Named hypothesis (Classical ROM envelope):** `t * eps + 4 t^2 / 2^digestBits`. -/
def CircleRomHypothesis (U : CircleUnmodelled) : Prop :=
  ∀ (s : CircleBaseFoldSchedule) (eps : Frac),
    U.rbr s ≤ eps →
    U.rom s s.classicalLogT ≤ CircleBaseFoldSchedule.romEnvelope s.digestBits s.classicalLogT eps

/-- Consistency witness showing the external hypotheses are mutually satisfiable. -/
def CircleUnmodelled.consistencyWitness : CircleUnmodelled :=
  { mca  := fun s => s.mcaTerm
    rbr  := fun s => s.rbrBound
    rbrQ := fun s => s.rbrBoundQ
    qrom := fun s logT => CircleBaseFoldSchedule.qromEnvelope s.digestBits logT s.kRounds s.rbrBoundQ
    rom  := fun s logT => CircleBaseFoldSchedule.romEnvelope s.digestBits logT s.rbrBound }

private theorem qromEnvelope_mono {d logT k : Nat} {e1 e2 : Frac} (h : e1 ≤ e2) :
    CircleBaseFoldSchedule.qromEnvelope d logT k e1 ≤ CircleBaseFoldSchedule.qromEnvelope d logT k e2 := by
  unfold CircleBaseFoldSchedule.qromEnvelope
  let c : Frac := ⟨6380 * (2 ^ logT) ^ 3, 2 ^ d, Nat.pow_pos (by decide)⟩
  have hmul : (((320 * ((2 ^ logT + k + 1) * (2 ^ logT + k)) : Nat) : Frac) * e1) ≤
      (((320 * ((2 ^ logT + k + 1) * (2 ^ logT + k)) : Nat) : Frac) * e2) := by
    rw [Frac.le_def] at h ⊢
    change (320 * ((2 ^ logT + k + 1) * (2 ^ logT + k)) * e1.num) * (1 * e2.den) ≤
      (320 * ((2 ^ logT + k + 1) * (2 ^ logT + k)) * e2.num) * (1 * e1.den)
    have h1 := Nat.mul_le_mul_left (320 * ((2 ^ logT + k + 1) * (2 ^ logT + k))) h
    simpa [Nat.mul_assoc] using h1
  have hadd := Frac.add_le_add hmul (Frac.le_refl c)
  rw [Frac.le_def] at hadd ⊢
  change (1016071 * _) * (10 ^ 6 * _) ≤ (1016071 * _) * (10 ^ 6 * _)
  have h2 := Nat.mul_le_mul_left (1016071 * 10 ^ 6) hadd
  calc (1016071 * _) * (10 ^ 6 * _) = (1016071 * 10 ^ 6) * (_ * _) := by ac_rfl
    _ ≤ (1016071 * 10 ^ 6) * (_ * _) := h2
    _ = (1016071 * _) * (10 ^ 6 * _) := by ac_rfl

private theorem romEnvelope_mono {d logT : Nat} {e1 e2 : Frac} (h : e1 ≤ e2) :
    CircleBaseFoldSchedule.romEnvelope d logT e1 ≤ CircleBaseFoldSchedule.romEnvelope d logT e2 := by
  unfold CircleBaseFoldSchedule.romEnvelope
  let c : Frac := ⟨4 * (2 ^ logT) ^ 2, 2 ^ d, Nat.pow_pos (by decide)⟩
  have hmul : (((2 ^ logT : Nat) : Frac) * e1) ≤ (((2 ^ logT : Nat) : Frac) * e2) := by
    rw [Frac.le_def] at h ⊢
    change (2 ^ logT * e1.num) * (1 * e2.den) ≤ (2 ^ logT * e2.num) * (1 * e1.den)
    have h1 := Nat.mul_le_mul_left (2 ^ logT) h
    simpa [Nat.mul_assoc] using h1
  exact Frac.add_le_add hmul (Frac.le_refl c)

theorem circle_hypotheses_consistent :
    CircleJohnsonHypothesis .consistencyWitness
      ∧ CircleRbrHypothesis .consistencyWitness
      ∧ CircleQromHypothesis .consistencyWitness
      ∧ CircleRomHypothesis .consistencyWitness :=
  ⟨fun _ _ _ _ _ => Frac.le_refl _,
   fun _ _ => ⟨Frac.le_refl _, Frac.le_refl _⟩,
   fun _ _ hrbr _ _ _ => qromEnvelope_mono hrbr,
   fun _ _ hrbr => romEnvelope_mono hrbr⟩

/-- **Generic Circle-BaseFold QROM soundness theorem** taking ANY deployed schedule `s` as input. -/
theorem circleBaseFold_qrom_sound
    (U : CircleUnmodelled)
    (hJ : CircleJohnsonHypothesis U)
    (hR : CircleRbrHypothesis U)
    (hQ : CircleQromHypothesis U)
    (s : CircleBaseFoldSchedule)
    (h_ok : s.check = true) :
    U.qrom s s.qromLogT ≤ Frac.twoNeg s.targetBits := by
  simp only [CircleBaseFoldSchedule.check, Bool.and_eq_true, decide_eq_true_eq] at h_ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, hm⟩, _⟩, hlo⟩, hhi⟩, hth⟩, _⟩, hk⟩, hqk⟩, hdep⟩, hqrom⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := h_ok
  have hmca := hJ s hm hlo hhi hth
  have hrbr := (hR s hmca).2
  exact Frac.le_trans (hQ s s.rbrBoundQ hrbr hk hqk hdep) hqrom

/-- **Generic Circle-BaseFold classical ROM soundness theorem** (`≤ 2^-128`). -/
theorem circleBaseFold_classical_sound
    (U : CircleUnmodelled)
    (hJ : CircleJohnsonHypothesis U)
    (hR : CircleRbrHypothesis U)
    (hC : CircleRomHypothesis U)
    (s : CircleBaseFoldSchedule)
    (h_ok : s.check = true) :
    U.rom s s.classicalLogT ≤ Frac.twoNeg 128 := by
  simp only [CircleBaseFoldSchedule.check, Bool.and_eq_true, decide_eq_true_eq] at h_ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, hm⟩, _⟩, hlo⟩, hhi⟩, hth⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hrom⟩, _⟩, _⟩, _⟩, _⟩ := h_ok
  have hmca := hJ s hm hlo hhi hth
  have hrbr := (hR s hmca).1
  exact Frac.le_trans (hC s s.rbrBound hrbr) hrom

/-! ### Deployed Schedules (Mirrored Verbatim from `crates/dsig-circle-p256/src/basefold.rs`) -/

def everyday80Standalone : CircleBaseFoldSchedule :=
  { name := "everyday80-standalone", profileTag := 0, logDeg := 12, logInvRate := 5, fold0 := 3,
    queries := 73, grindBits := 20, digestBits := 256, saltBits := 128, extDeg := 1, listM := 8,
    qromLogT := 40, targetBits := 80, classicalLogT := 60, kRounds := 40,
    sLoNum := 176776, sLoDen := 1000000, sHiNum := 176777, sHiDen := 1000000 }

def everyday80Linked : CircleBaseFoldSchedule :=
  { everyday80Standalone with name := "everyday80-linked", kRounds := 60 }

def standard128Standalone : CircleBaseFoldSchedule :=
  { name := "standard128-standalone", profileTag := 1, logDeg := 12, logInvRate := 5, fold0 := 3,
    queries := 104, grindBits := 22, digestBits := 400, saltBits := 256, extDeg := 2, listM := 12,
    qromLogT := 64, targetBits := 128, classicalLogT := 64, kRounds := 40,
    sLoNum := 176776, sLoDen := 1000000, sHiNum := 176777, sHiDen := 1000000 }

def standard128Linked : CircleBaseFoldSchedule :=
  { name := "standard128-linked", profileTag := 1, logDeg := 13, logInvRate := 8, fold0 := 4,
    queries := 64, grindBits := 22, digestBits := 400, saltBits := 256, extDeg := 2, listM := 24,
    qromLogT := 64, targetBits := 128, classicalLogT := 64, kRounds := 60,
    sLoNum := 1, sLoDen := 16, sHiNum := 1, sHiDen := 16 }

/-- The linked `Standard128` schedule shipped until 2026-12-12: rate `1/64`, `m = 12`, 87 queries.
Rate `1/256` buys `3.970` bits a query against its `2.941`. -/
def standard128LinkedRate64 : CircleBaseFoldSchedule :=
  { standard128Linked with
    logInvRate := 6, queries := 87, listM := 12, sLoNum := 1, sLoDen := 8, sHiNum := 1, sHiDen := 8 }

def deployedSchedules : List CircleBaseFoldSchedule :=
  [everyday80Standalone, everyday80Linked, standard128Standalone, standard128Linked]

set_option exponentiation.threshold 2048 in
theorem everyday80Standalone_checked : everyday80Standalone.check = true := by decide +kernel
set_option exponentiation.threshold 2048 in
theorem everyday80Linked_checked : everyday80Linked.check = true := by decide +kernel
set_option exponentiation.threshold 2048 in
theorem standard128Standalone_checked : standard128Standalone.check = true := by decide +kernel
set_option exponentiation.threshold 2048 in
theorem standard128Linked_checked : standard128Linked.check = true := by decide +kernel

/-- Concrete QROM soundness of deployed `Everyday80` standalone (`≤ 2^-80` at `t = 2^40`). -/
theorem everyday80Standalone_qrom_sound (U : CircleUnmodelled)
    (hJ : CircleJohnsonHypothesis U) (hR : CircleRbrHypothesis U) (hQ : CircleQromHypothesis U) :
    U.qrom everyday80Standalone 40 ≤ Frac.twoNeg 80 :=
  circleBaseFold_qrom_sound U hJ hR hQ everyday80Standalone everyday80Standalone_checked

/-- Concrete classical ROM soundness of deployed `Everyday80` standalone (`≤ 2^-128`). -/
theorem everyday80Standalone_classical_sound (U : CircleUnmodelled)
    (hJ : CircleJohnsonHypothesis U) (hR : CircleRbrHypothesis U) (hC : CircleRomHypothesis U) :
    U.rom everyday80Standalone 60 ≤ Frac.twoNeg 128 :=
  circleBaseFold_classical_sound U hJ hR hC everyday80Standalone everyday80Standalone_checked

/-- Concrete QROM soundness of deployed `Everyday80` linked (`≤ 2^-80` at `t = 2^40`). -/
theorem everyday80Linked_qrom_sound (U : CircleUnmodelled)
    (hJ : CircleJohnsonHypothesis U) (hR : CircleRbrHypothesis U) (hQ : CircleQromHypothesis U) :
    U.qrom everyday80Linked 40 ≤ Frac.twoNeg 80 :=
  circleBaseFold_qrom_sound U hJ hR hQ everyday80Linked everyday80Linked_checked

/-- Concrete QROM-128 soundness of deployed `Standard128` standalone (`≤ 2^-128` at `t = 2^64`). -/
theorem standard128Standalone_qrom_sound (U : CircleUnmodelled)
    (hJ : CircleJohnsonHypothesis U) (hR : CircleRbrHypothesis U) (hQ : CircleQromHypothesis U) :
    U.qrom standard128Standalone 64 ≤ Frac.twoNeg 128 :=
  circleBaseFold_qrom_sound U hJ hR hQ standard128Standalone standard128Standalone_checked

/-- Concrete QROM-128 soundness of deployed `Standard128` linked (`≤ 2^-128` at `t = 2^64`). -/
theorem standard128Linked_qrom_sound (U : CircleUnmodelled)
    (hJ : CircleJohnsonHypothesis U) (hR : CircleRbrHypothesis U) (hQ : CircleQromHypothesis U) :
    U.qrom standard128Linked 64 ≤ Frac.twoNeg 128 :=
  circleBaseFold_qrom_sound U hJ hR hQ standard128Linked standard128Linked_checked

/-! ### Negative Tightness Theorems -/

set_option exponentiation.threshold 2048 in
theorem standard128Standalone_one_fewer_query_fails :
    ({ standard128Standalone with queries := 103 } : CircleBaseFoldSchedule).check = false := by
  decide +kernel

set_option exponentiation.threshold 2048 in
theorem standard128Linked_one_fewer_query_fails :
    ({ standard128Linked with queries := 63 } : CircleBaseFoldSchedule).check = false := by
  decide +kernel

set_option exponentiation.threshold 2048 in
/-- The rate-`1/64` linked schedule meets the target at its 87 queries and misses it at 86: the
move to rate `1/256` keeps the target and takes the least count it admits. -/
theorem standard128LinkedRate64_checked_and_tight :
    standard128LinkedRate64.check = true ∧
    ({ standard128LinkedRate64 with queries := 86 } : CircleBaseFoldSchedule).check = false := by
  decide +kernel

set_option exponentiation.threshold 2048 in
/-- The `Standard128` counts shipped before the QROM bound credited half the grinding (100
standalone, 83 linked at rate `1/64`) miss it now (118.8 QROM bits each). -/
theorem standard128_old_counts_fail :
    ({ standard128Standalone with queries := 100 } : CircleBaseFoldSchedule).check = false ∧
    ({ standard128LinkedRate64 with queries := 83 } : CircleBaseFoldSchedule).check = false := by
  decide +kernel

set_option exponentiation.threshold 2048 in
/-- Crediting all 22 grinding bits against the quantum adversary, those counts passed the QROM
envelope (129.8 bits): their error was the crediting, not the arithmetic. -/
theorem standard128_old_counts_passed_with_full_credit :
    CircleBaseFoldSchedule.qromEnvelope 400 64 40
        ({ standard128Standalone with queries := 100 } : CircleBaseFoldSchedule).rbrBound
      ≤ Frac.twoNeg 128 ∧
    CircleBaseFoldSchedule.qromEnvelope 400 64 60
        ({ standard128LinkedRate64 with queries := 83 } : CircleBaseFoldSchedule).rbrBound
      ≤ Frac.twoNeg 128 := by
  decide +kernel

set_option exponentiation.threshold 2048 in
theorem everyday80_fails_as_qrom128 :
    ({ everyday80Standalone with qromLogT := 64, targetBits := 128 } : CircleBaseFoldSchedule).check = false := by
  decide +kernel

/-! ### Pinned Descriptors (Checked Byte-for-Byte by Rust `dsig-circle-p256`) -/

/--
info: circle-p256 name=everyday80-standalone profile=0 log_deg=12 log_inv_rate=5 fold0=3 queries=73 grind=20 digest_bytes=32 salt_bytes=16 ext_deg=1 list_m=8 qrom_log_t=40 target_bits=80
circle-p256 name=everyday80-linked profile=0 log_deg=12 log_inv_rate=5 fold0=3 queries=73 grind=20 digest_bytes=32 salt_bytes=16 ext_deg=1 list_m=8 qrom_log_t=40 target_bits=80
circle-p256 name=standard128-standalone profile=1 log_deg=12 log_inv_rate=5 fold0=3 queries=104 grind=22 digest_bytes=50 salt_bytes=32 ext_deg=2 list_m=12 qrom_log_t=64 target_bits=128
circle-p256 name=standard128-linked profile=1 log_deg=13 log_inv_rate=8 fold0=4 queries=64 grind=22 digest_bytes=50 salt_bytes=32 ext_deg=2 list_m=24 qrom_log_t=64 target_bits=128
-/
#guard_msgs in
#eval IO.println (String.intercalate "\n" (deployedSchedules.map CircleBaseFoldSchedule.descriptor))

end Dsig.Crypto.CircleP256
