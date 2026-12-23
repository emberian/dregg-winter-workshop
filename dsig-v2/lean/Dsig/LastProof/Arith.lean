-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Crypto.DovetailBitLift
import Dsig.Piop.TwistZeroCheck
import Dsig.Tactics.StdAxioms

/-!
# `Dsig.LastProof.Arith` — a product of a binary field, checked over a prime field at one point

Solana's machine has no carry-less product and one-instruction arithmetic modulo a 31-bit prime. The last proof before Solana is
therefore over a prime field, and what it has to say of the proofs before it is mostly products of `GF(2^192)`. This file is
the reduction of such a product to one equation of a prime field's extension `E`.

Write the elements of `K φ = GF(2)[X]/(φ)` as lists of bits. Over the *integers*,

    a(X) b(X) + q(X) φ(X) + c(X) = v(X) + 2 h(X)                                                           (∗)

for some bits `q` (the quotient) and small `h` (the carries) exactly when `v = a b + c` in `K φ`. (∗) is an equation of polynomials
with coefficients below the prime, so it holds in `ℤ[X]` when it holds modulo the prime, and it is checked at a random `β ∈ E`,
where each side is a linear function of the committed bits.

* `product_of_identity`: (∗) gives `v = a b + c` in `K φ`.
* `row_points`: where `v ≠ a b + c`, (∗) holds at no more than `D` points of `E`, whatever `q` and `h` are.
* `chain_points`: the same of a whole run `V (i + 2) = V (i + 1) V i + c` with public ends, all rows at one point.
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

/-- What the columns of one row are allowed to hold: bits, in no more places than the field has, and carries of seven bits. -/
structure RowOk (d : Nat) (a b q c v h : List Nat) : Prop where
  a1 : ∀ x ∈ a, x ≤ 1
  b1 : ∀ x ∈ b, x ≤ 1
  q1 : ∀ x ∈ q, x ≤ 1
  c1 : ∀ x ∈ c, x ≤ 1
  v1 : ∀ x ∈ v, x ≤ 1
  h1 : ∀ x ∈ h, x ≤ 127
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
    (lhs φ a b q c).length ≤ 2 * φ.low.length ∧ ∀ x ∈ lhs φ a b q c, x ≤ 2 * φ.low.length + 1 := by
  have hd := φ.pos
  constructor
  · have h1 := length_nMul_le a b φ.low.length (φ.low.length - 1) r.al (by have := r.bl; omega)
    have h2 := length_nMul_le q (modN φ) φ.low.length φ.low.length r.ql (by rw [length_modN]; omega)
    have h3 := r.cl
    rw [lhs, length_nAdd, length_nAdd]
    omega
  · intro x hx
    have h1 : ∀ x ∈ nMul a b, x ≤ φ.low.length := fun x hx => by
      have := nMul_le a b 1 r.a1 r.b1 x hx
      have := r.al
      omega
    have h2 : ∀ x ∈ nMul q (modN φ), x ≤ φ.low.length := fun x hx => by
      have := nMul_le q (modN φ) 1 r.q1 (modN_le φ) x hx
      have := r.ql
      omega
    have := nAdd_le _ _ _ _ (nAdd_le _ _ _ _ h1 h2) r.c1 x hx
    omega

theorem rhs_bounds {d : Nat} {a b q c v h : List Nat} (r : RowOk d a b q c v h) :
    (rhs v h).length ≤ 2 * d ∧ ∀ x ∈ rhs v h, x ≤ 255 := by
  constructor
  · have := r.vl
    have := r.hl
    rw [rhs, length_nAdd, nScale, List.length_map]
    omega
  · intro x hx
    exact nAdd_le _ _ _ _ r.v1 (nScale_le 2 127 h r.h1) x hx

/-- **One row.** Where the bits `v` are not `a b + c` in `K φ`, the sides of (∗) agree at fewer than `2 d` points. -/
theorem row_points (φ : Modulus GF2) (p : Nat) (hp : 2 * φ.low.length + 1 < p) (hp' : 255 < p)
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

/-! ## A run of products -/

/-- The run the thin thread is of: each value is the product of the two before it, and `c`. -/
structure Run (φ : Modulus GF2) (N : Nat) (first second c last : K φ) (V : Nat → K φ) : Prop where
  first : V 0 = first
  second : V 1 = second
  step : ∀ i, i + 2 < N → V (i + 2) = add (mul (V (i + 1)) (V i)) c
  last : V (N - 1) = last

/-- What is checked of all rows at the point `β`. The public values are given by their bits. -/
structure At (φ : Modulus GF2) (N : Nat) (first second c last : List Nat) (V Q H : Nat → List Nat) (β : E) : Prop where
  first : evN β (V 0) = evN β first
  second : evN β (V 1) = evN β second
  step : ∀ i, i + 2 < N → evN β (lhs φ (V (i + 1)) (V i) (Q i) c) = evN β (rhs (V (i + 2)) (H i))
  last : evN β (V (N - 1)) = evN β last

/-- Bits, `d` of them at most. -/
def Bits (d : Nat) (l : List Nat) : Prop := (∀ x ∈ l, x ≤ 1) ∧ l.length ≤ d

theorem ends_points (φ : Modulus GF2) (p : Nat) (hp : 1 < p)
    (hinj : ∀ a b : Nat, a < p → b < p → (natToRing a : E) = natToRing b → a = b)
    {u v : List Nat} (hu : Bits φ.low.length u) (hv : Bits φ.low.length v) (hne : reduce2phi φ u ≠ reduce2phi φ v)
    (S : List E) (hS : S.Nodup) :
    (S.filter fun β => decide (evN β u = evN β v)).length ≤ 2 * φ.low.length - 1 := by
  have hd := φ.pos
  have hu2 := hu.2
  have hv2 := hv.2
  exact evN_agree_le p _ (by omega) hinj _ _ (fun x hx => by have := hu.1 x hx; omega)
    (fun x hx => by have := hv.1 x hx; omega) (by omega) (by omega)
    (fun h => hne (by rw [reduce2phi_eq_evN, reduce2phi_eq_evN]; exact evN_congr _ _ _ h)) S hS

open Classical in
/-- **A run.** When the committed bits are not a run between the public values, all the equations hold together at fewer than
`2 d` points `β`, however many rows there are. -/
theorem chain_points (φ : Modulus GF2) (p : Nat) (hp : 2 * φ.low.length + 1 < p) (hp' : 255 < p)
    (hinj : ∀ a b : Nat, a < p → b < p → (natToRing a : E) = natToRing b → a = b)
    (N : Nat) (first second c last : List Nat) (V Q H : Nat → List Nat)
    (hf : Bits φ.low.length first) (hs : Bits φ.low.length second) (hc : Bits φ.low.length c)
    (hl : Bits φ.low.length last) (hV : ∀ i, Bits φ.low.length (V i)) (hQ : ∀ i, Bits φ.low.length (Q i))
    (hH : ∀ i, (∀ x ∈ H i, x ≤ 127) ∧ (H i).length ≤ 2 * φ.low.length)
    (hbad : ¬ Run φ N (reduce2phi φ first) (reduce2phi φ second) (reduce2phi φ c) (reduce2phi φ last)
      (fun i => reduce2phi φ (V i)))
    (S : List E) (hS : S.Nodup) :
    (S.filter fun β => decide (At φ N first second c last V Q H β)).length ≤ 2 * φ.low.length - 1 := by
  have mono : ∀ (P : E → Prop), (∀ β, At φ N first second c last V Q H β → P β) →
      (S.filter fun β => decide (P β)).length ≤ 2 * φ.low.length - 1 →
      (S.filter fun β => decide (At φ N first second c last V Q H β)).length ≤ 2 * φ.low.length - 1 :=
    fun P h hle => Nat.le_trans (Twist.length_filter_mono S _ _ (fun β _ hβ =>
      decide_eq_true (h β (of_decide_eq_true hβ)))) hle
  have conv : ∀ (u v : E → E), (S.filter fun β => decide (u β = v β)).length ≤ 2 * φ.low.length - 1 →
      (S.filter fun β => @decide (u β = v β) (Classical.propDecidable _)).length ≤ 2 * φ.low.length - 1 := by
    intro u v h
    refine Nat.le_trans (Nat.le_of_eq ?_) h
    congr 1
    apply List.filter_congr
    intro β _
    exact decide_eq_decide.mpr Iff.rfl
  by_cases h1 : reduce2phi φ (V 0) = reduce2phi φ first
  · by_cases h2 : reduce2phi φ (V 1) = reduce2phi φ second
    · by_cases h3 : reduce2phi φ (V (N - 1)) = reduce2phi φ last
      · have h4 : ∃ i, i + 2 < N ∧ reduce2phi φ (V (i + 2)) ≠
            add (mul (reduce2phi φ (V (i + 1))) (reduce2phi φ (V i))) (reduce2phi φ c) := by
          apply Classical.byContradiction
          intro hno
          exact hbad ⟨h1, h2, fun i hi => Classical.byContradiction fun h => hno ⟨i, hi, h⟩, h3⟩
        obtain ⟨i, hi, hne⟩ := h4
        exact mono _ (fun β h => h.step i hi) (conv _ _ (row_points φ p hp hp' hinj
          ⟨(hV _).1, (hV _).1, (hQ _).1, hc.1, (hV _).1, (hH i).1, (hV _).2, (hV _).2, (hQ _).2, hc.2, (hV _).2, (hH i).2⟩
          hne S hS))
      · exact mono _ (fun β h => h.last) (conv _ _ (ends_points φ p (by omega) hinj (hV _) hl h3 S hS))
    · exact mono _ (fun β h => h.second) (conv _ _ (ends_points φ p (by omega) hinj (hV _) hs h2 S hS))
  · exact mono _ (fun β h => h.first) (conv _ _ (ends_points φ p (by omega) hinj (hV _) hf h1 S hS))

end Points

#assert_std_axioms product_of_identity row_points chain_points

end Dsig.LastProof
