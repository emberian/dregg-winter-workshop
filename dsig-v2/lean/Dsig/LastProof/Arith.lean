-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Crypto.DovetailBitLift
import Dsig.Piop.TwistZeroCheck
import Dsig.Tactics.StdAxioms

/-!
# `Dsig.LastProof.Arith` — a product of a binary field, checked over a prime field at one point

Solana's machine has no carry-less product and one-instruction arithmetic modulo a 31-bit prime. The last proof before Solana is
therefore over a prime field, and what it has to say of the proofs before it is mostly products of a binary field. This file is
the reduction of such a product to one equation of a prime field's extension `E`, for a field given by one modulus over `GF(2)`;
`Dsig.LastProof.K192Row` is the same for `GF2_64[Z] / (Z^3 + Z + 1)`, three words a value, and is what the table uses.

Write the elements of `K φ = GF(2)[X]/(φ)` as lists of small numbers, read modulo two. Over the *integers*,

    a(X) b(X) + q(X) φ(X) + c(X) = v(X) + 2 h(X)                                                           (∗)

for some `q` (the quotient) and `h` (the carries) exactly when `v = a b + c` in `K φ`. (∗) is an equation of polynomials
with coefficients below the prime, so it holds in `ℤ[X]` when it holds modulo the prime, and it is checked at a random `β ∈ E`,
where each side is a linear function of the committed cells.

Nothing in (∗) asks that a coefficient of `a`, `b`, `q` or `v` be a bit: it is read modulo two. What the reduction needs is that no
coefficient of either side reaches the prime. So a cell is a digit below five, and a carry is a few such digits.

* `product_of_identity`: (∗) gives `v = a b + c` in `K φ`.
* `evN_agree_le`: two polynomials with coefficients below the prime that differ agree at no more points than their degree.
* `row_points`: where `v ≠ a b + c`, (∗) holds at no more than `D` points of `E`, whatever `q` and `h` are.
-/

namespace Dsig.LastProof

set_option autoImplicit false

open Dsig.Piop Dsig.BinField Dsig.Crypto.DovetailBitLift
open CommRingOps LawfulCommRing

/-! ## The identity over the integers -/

section Identity

variable (φ : Modulus GF2)

/-- The modulus as a polynomial with coefficients `0` and `1`, its leading one included. -/
def modN : List Nat := φ.full.map fun b => (GF2.toBool b).toNat

/-- The left side of (∗). -/
def lhs (a b q c : List Nat) : List Nat := nAdd (nAdd (nMul a b) (nMul q (modN φ))) c

/-- The right side of (∗). -/
def rhs (v h : List Nat) : List Nat := nAdd v (nScale 2 h)

theorem evN_modN : evN (K.X φ) (modN φ) = (zero : K φ) := by
  rw [← reduce2phi_eq_evN]
  have hm : (modN φ).map mod2 = φ.full := by
    rw [modN, List.map_map]
    conv => rhs; rw [← List.map_id φ.full]
    apply List.map_congr_left
    intro b _
    show mod2 ((b : Bool).toNat) = b
    cases (b : Bool) <;> rfl
  have := red_full (m := φ)
  rw [red_mk] at this
  apply K.ext
  show modg φ.low ((modN φ).map mod2) = _
  rw [hm]
  exact congrArg Subtype.val this

/-- (∗), coefficient by coefficient, is the product in `K φ`. -/
theorem product_of_identity (a b q c v h : List Nat)
    (hid : ∀ n, (lhs φ a b q c).getD n 0 = (rhs v h).getD n 0) :
    reduce2phi φ v = add (mul (reduce2phi φ a) (reduce2phi φ b)) (reduce2phi φ c) := by
  have h1 := evN_congr (K.X φ) _ _ hid
  have h2 : (natToRing 2 : K φ) = zero := by
    show add one (add one zero) = zero
    rw [add_zero, K_two_eq_zero]
  rw [lhs, rhs, evN_nAdd, evN_nAdd, evN_nAdd, evN_nMul, evN_nMul, evN_nScale, evN_modN, h2, mul_zero, add_zero,
    zero_mul, add_zero] at h1
  rw [reduce2phi_eq_evN, reduce2phi_eq_evN, reduce2phi_eq_evN, reduce2phi_eq_evN]
  exact h1.symm

end Identity

/-! ## At a random point of the prime field's extension -/

section Points

variable {E : Type} [LawfulIntegralDomain E] [DecidableEq E]

/-- Two polynomials with coefficients in `[0, p)` that differ in one agree at no more points than their degree. -/
theorem evN_agree_le (p D : Nat) (hp : 0 < p)
    (hinj : ∀ a b : Nat, a < p → b < p → (natToRing a : E) = natToRing b → a = b)
    (P Q : List Nat) (hP : ∀ x ∈ P, x < p) (hQ : ∀ x ∈ Q, x < p) (hPl : P.length ≤ D + 1) (hQl : Q.length ≤ D + 1)
    (hne : ¬ ∀ n, P.getD n 0 = Q.getD n 0) (S : List E) (hS : S.Nodup) :
    (S.filter fun β => decide (evN β P = evN β Q)).length ≤ D := by
  let R : UniPoly E := ⟨UniPoly.subCoeffs (P.map natToRing) (Q.map natToRing)⟩
  have hR : R.coeffs.length ≤ D + 1 := by
    refine Nat.le_trans (UniPoly.subCoeffs_length_le _ _) ?_
    simp only [List.length_map]
    exact Nat.max_le.mpr ⟨hPl, hQl⟩
  have hf : (S.filter fun β => decide (evN β P = evN β Q)) = S.filter fun β => decide (R.eval β = zero) := by
    apply List.filter_congr
    intro β _
    show decide (evN β P = evN β Q) =
      decide (UniPoly.evalCoeffs (UniPoly.subCoeffs (P.map natToRing) (Q.map natToRing)) β = zero)
    rw [UniPoly.evalCoeffs_sub]
    exact decide_eq_decide.mpr ⟨fun h => by
      show sub (evN β P) (evN β Q) = zero
      rw [h, sub_self], fun h => LawfulCommRing.eq_of_sub_eq_zero h⟩
  rw [hf]
  apply Nat.le_of_not_lt
  intro hgt
  have hco := getD_eq_of_subCoeffs_zero _ _ (all_zero_of_roots_gt_deg _ R S hS hR hgt)
  apply hne
  intro n
  have h := hco n
  rw [getD_map_natToRing, getD_map_natToRing] at h
  exact hinj _ _ (getD_lt p hp P hP n) (getD_lt p hp Q hQ n) h

/-- A product of polynomials with coefficients up to `P` and up to `T`. -/
theorem nMul_le_of : ∀ (p q : List Nat) (P T : Nat), (∀ c ∈ p, c ≤ P) → (∀ c ∈ q, c ≤ T) →
    ∀ c ∈ nMul p q, c ≤ p.length * (P * T)
  | [], _, _, _, _, _ => by simp [nMul]
  | a :: p, q, P, T, hp, hq => by
    intro c hc
    rw [nMul] at hc
    have ha : a ≤ P := hp a (by simp)
    have h2 : ∀ c ∈ (0 :: nMul p q), c ≤ p.length * (P * T) := by
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact Nat.zero_le _
      · exact nMul_le_of p q P T (fun c hc => hp c (by simp [hc])) hq c hc
    have h3 := nAdd_le _ _ _ _ (nScale_le a T q hq) h2 c hc
    have h4 : a * T ≤ P * T := Nat.mul_le_mul_right T ha
    rw [List.length_cons, Nat.succ_mul]
    omega

/-- What the columns of one row are allowed to hold: digits below five, in no more places than the field has, and carries of three
such digits. -/
structure RowOk (d : Nat) (a b q c v h : List Nat) : Prop where
  a1 : ∀ x ∈ a, x ≤ 4
  b1 : ∀ x ∈ b, x ≤ 4
  q1 : ∀ x ∈ q, x ≤ 4
  c1 : ∀ x ∈ c, x ≤ 4
  v1 : ∀ x ∈ v, x ≤ 4
  h1 : ∀ x ∈ h, x ≤ 124
  al : a.length ≤ d
  bl : b.length ≤ d
  ql : q.length ≤ d
  cl : c.length ≤ d
  vl : v.length ≤ d
  hl : h.length ≤ 2 * d

theorem modN_le (φ : Modulus GF2) : ∀ x ∈ modN φ, x ≤ 1 := by
  intro x hx
  simp only [modN, List.mem_map] at hx
  obtain ⟨b, _, rfl⟩ := hx
  exact Bool.toNat_le _

theorem length_modN (φ : Modulus GF2) : (modN φ).length = φ.low.length + 1 := by
  simp [modN, Modulus.full]

theorem lhs_bounds (φ : Modulus GF2) {a b q c v h : List Nat} (r : RowOk φ.low.length a b q c v h) :
    (lhs φ a b q c).length ≤ 2 * φ.low.length ∧ ∀ x ∈ lhs φ a b q c, x ≤ 20 * φ.low.length + 4 := by
  have hd := φ.pos
  constructor
  · have h1 := length_nMul_le a b φ.low.length (φ.low.length - 1) r.al (by have := r.bl; omega)
    have h2 := length_nMul_le q (modN φ) φ.low.length φ.low.length r.ql (by rw [length_modN]; omega)
    have h3 := r.cl
    rw [lhs, length_nAdd, length_nAdd]
    omega
  · intro x hx
    have h1 : ∀ x ∈ nMul a b, x ≤ 16 * φ.low.length := fun x hx => by
      have h := nMul_le_of a b 4 4 r.a1 r.b1 x hx
      have := Nat.mul_le_mul_right (4 * 4) r.al
      omega
    have h2 : ∀ x ∈ nMul q (modN φ), x ≤ 4 * φ.low.length := fun x hx => by
      have h := nMul_le_of q (modN φ) 4 1 r.q1 (modN_le φ) x hx
      have := Nat.mul_le_mul_right (4 * 1) r.ql
      omega
    have := nAdd_le _ _ _ _ (nAdd_le _ _ _ _ h1 h2) r.c1 x hx
    omega

theorem rhs_bounds {d : Nat} {a b q c v h : List Nat} (r : RowOk d a b q c v h) :
    (rhs v h).length ≤ 2 * d ∧ ∀ x ∈ rhs v h, x ≤ 252 := by
  constructor
  · have := r.vl
    have := r.hl
    rw [rhs, length_nAdd, nScale, List.length_map]
    omega
  · intro x hx
    exact nAdd_le _ _ _ _ r.v1 (nScale_le 2 124 h r.h1) x hx

/-- **One row.** Where `v` is not `a b + c` in `K φ`, the sides of (∗) agree at fewer than `2 d` points. -/
theorem row_points (φ : Modulus GF2) (p : Nat) (hp : 20 * φ.low.length + 4 < p) (hp' : 252 < p)
    (hinj : ∀ a b : Nat, a < p → b < p → (natToRing a : E) = natToRing b → a = b)
    {a b q c v h : List Nat} (r : RowOk φ.low.length a b q c v h)
    (hne : reduce2phi φ v ≠ add (mul (reduce2phi φ a) (reduce2phi φ b)) (reduce2phi φ c))
    (S : List E) (hS : S.Nodup) :
    (S.filter fun β => decide (evN β (lhs φ a b q c) = evN β (rhs v h))).length ≤ 2 * φ.low.length - 1 := by
  have hd := φ.pos
  have hl := lhs_bounds φ r
  have hr := rhs_bounds r
  exact evN_agree_le p _ (by omega) hinj _ _ (fun x hx => by have := hl.2 x hx; omega)
    (fun x hx => by have := hr.2 x hx; omega) (by omega) (by omega)
    (fun h => hne (product_of_identity φ a b q c v _ h)) S hS

end Points

#assert_std_axioms product_of_identity row_points

end Dsig.LastProof
