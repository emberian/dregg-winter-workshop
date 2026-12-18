import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Jaune.EC

/-!
# `DsigReal.JauneField` — Jaune's `FieldElement m` is `ZMod m` on canonical residues

Jaune computes in `FieldElement m`, a residue `val` with `+`, `*` reducing mod `m`, `-` through
`Int.emod`, `^` by `Nat.powMod`, `⁻¹` by the extended Euclidean algorithm and `-x = m - x`.
`fe n x` reads it in `ZMod n`; for `m = n` (`hm`) every operation commutes with `fe` (`fe_add`,
`fe_mul`, `fe_sub`, `fe_ofNat`, `fe_lit`, `fe_pow`, `fe_neg`, and for `m` prime `fe_inv`,
`fe_div`). The results are canonical (`val < m`), and on canonical residues equality is equality
in `ZMod m` (`eq_iff`). `ee_spec` is Bézout's identity for Jaune's `extendedEuclidean`.
-/

namespace DsigReal.JauneField

open Jaune (FieldElement extendedEuclidean)

set_option autoImplicit false

/-- Bézout's identity for Jaune's extended Euclidean algorithm. -/
theorem ee_spec : ∀ x y : ℕ, (extendedEuclidean x y).1 * x + (extendedEuclidean x y).2.1 * y =
    (extendedEuclidean x y).2.2 ∧ (extendedEuclidean x y).2.2 = Nat.gcd x y
  | x, y => by
    rw [extendedEuclidean]
    by_cases hx : x > 0
    · simp only [hx, ↓reduceDIte]
      by_cases hy : y > 0
      · simp only [hy, ↓reduceDIte]
        by_cases hxy : x < y
        · simp only [hxy, ↓reduceDIte]
          have := Nat.mod_lt y hx
          obtain ⟨ih1, ih2⟩ := ee_spec (y % x) x
          rcases h : extendedEuclidean (y % x) x with ⟨cy, cx, d⟩
          rw [h] at ih1 ih2
          simp only at ih1 ih2 ⊢
          refine ⟨?_, by rw [ih2, ← Nat.gcd_rec]⟩
          have e' := Int.mul_ediv_add_emod (y : ℤ) x
          push_cast at ih1
          linear_combination ih1 - cy * e'
        · simp only [hxy, ↓reduceDIte]
          by_cases hyx : y < x
          · simp only [hyx, ↓reduceDIte]
            have := Nat.mod_lt x hy
            obtain ⟨ih1, ih2⟩ := ee_spec y (x % y)
            rcases h : extendedEuclidean y (x % y) with ⟨cy, cx, d⟩
            rw [h] at ih1 ih2
            simp only at ih1 ih2 ⊢
            refine ⟨?_, by rw [ih2, Nat.gcd_comm y, ← Nat.gcd_rec, Nat.gcd_comm]⟩
            have e' := Int.mul_ediv_add_emod (x : ℤ) y
            push_cast at ih1
            linear_combination ih1 - cx * e'
          · simp only [hyx, ↓reduceDIte]
            have : x = y := by omega
            subst this
            simp
      · simp only [hy, ↓reduceDIte]
        have : y = 0 := by omega
        subst this
        simp
    · simp only [hx, ↓reduceDIte]
      have : x = 0 := by omega
      subst this
      simp
termination_by x y => x + y

variable {m : ℕ}

/-- A residue of `FieldElement m` read in `ZMod n`. -/
def fe (n : ℕ) (x : FieldElement m) : ZMod n := (x.val : ZMod n)

/-- Canonical: `val < m`. -/
def Canon (x : FieldElement m) : Prop := x.val < m

section Ring

variable {n : ℕ} (hm : m = n)
include hm

theorem fe_add (x y : FieldElement m) : fe n (x + y) = fe n x + fe n y := by
  subst hm
  show (((x.val + y.val) % m : ℕ) : ZMod m) = _
  rw [ZMod.natCast_mod, Nat.cast_add]; rfl

theorem fe_mul (x y : FieldElement m) : fe n (x * y) = fe n x * fe n y := by
  subst hm
  show (((x.val * y.val) % m : ℕ) : ZMod m) = _
  rw [ZMod.natCast_mod, Nat.cast_mul]; rfl

theorem fe_sub [NeZero m] (x y : FieldElement m) : fe n (x - y) = fe n x - fe n y := by
  subst hm
  show (((Int.ofNat x.val - Int.ofNat y.val) % (m : ℤ)).natAbs : ZMod m) = _
  have h0 : 0 ≤ (Int.ofNat x.val - Int.ofNat y.val) % (m : ℤ) :=
    Int.emod_nonneg _ (by exact_mod_cast NeZero.ne m)
  rw [← Int.cast_natCast, Int.natAbs_of_nonneg h0, ZMod.intCast_mod]
  simp [fe]

theorem fe_ofNat (k : ℕ) : fe n (FieldElement.ofNat k : FieldElement m) = k := by
  subst hm
  show ((k % m : ℕ) : ZMod m) = _
  rw [ZMod.natCast_mod]

theorem fe_lit (k : ℕ) : fe n (OfNat.ofNat k : FieldElement m) = (k : ZMod n) := fe_ofNat hm k

theorem fe_pow (h1 : 1 < m) (x : FieldElement m) (e : ℕ) : fe n (x ^ e) = fe n x ^ e := by
  subst hm
  show ((Jaune.Nat.powMod x.val e m : ℕ) : ZMod m) = _
  rw [Jaune.Nat.powMod_eq]
  simp only [show ¬ m ≤ 1 by omega, ↓reduceIte]
  rw [ZMod.natCast_mod, Nat.cast_pow]; rfl

theorem fe_neg {x : FieldElement m} (hx : Canon x) : fe n (-x) = -fe n x := by
  subst hm
  show fe m (FieldElement.ofNat (m - x.val)) = _
  rw [fe_ofNat rfl, Nat.cast_sub (le_of_lt hx), ZMod.natCast_self, zero_sub]; rfl

theorem fe_inv (hp : m.Prime) {x : FieldElement m} (hx : Canon x) : fe n x⁻¹ = (fe n x)⁻¹ := by
  subst hm
  show ((((extendedEuclidean x.val m).1 % (m : ℤ)).natAbs : ℕ) : ZMod m) = _
  have h0 : 0 ≤ (extendedEuclidean x.val m).1 % (m : ℤ) :=
    Int.emod_nonneg _ (by exact_mod_cast hp.ne_zero)
  rw [← Int.cast_natCast, Int.natAbs_of_nonneg h0, ZMod.intCast_mod]
  obtain ⟨e1, e2⟩ := ee_spec x.val m
  by_cases hx0 : x.val = 0
  · have : fe m x = 0 := by simp [fe, hx0]
    rw [this, ZMod.inv_zero]
    have hc : (extendedEuclidean 0 m).1 = 0 := by rw [extendedEuclidean]; simp
    rw [hx0, hc]; simp
  · have hg : Nat.gcd x.val m = 1 := by
      have hc : Nat.Coprime m x.val :=
        (Nat.Prime.coprime_iff_not_dvd hp).2 fun hd => hx0 (Nat.eq_zero_of_dvd_of_lt hd hx)
      exact hc.symm
    rw [hg] at e2
    rw [e2] at e1
    have e1' := congrArg (fun z : ℤ => (z : ZMod m)) e1
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero,
      add_zero, Nat.cast_one, Int.cast_one] at e1'
    rw [fe, ZMod.inv_eq_of_mul_eq_one _ _ _ (by rw [mul_comm]; exact e1')]

theorem fe_div (hp : m.Prime) (x : FieldElement m) {y : FieldElement m} (hy : Canon y) :
    fe n (x / y) = fe n x * (fe n y)⁻¹ := by
  show fe n (x * y⁻¹) = _
  rw [fe_mul hm, fe_inv hm hp hy]

end Ring

/-! ## Canonical residues -/

section Canon

variable [NeZero m]

theorem canon_add (x y : FieldElement m) : Canon (x + y) := Nat.mod_lt _ (NeZero.pos m)
theorem canon_mul (x y : FieldElement m) : Canon (x * y) := Nat.mod_lt _ (NeZero.pos m)
theorem canon_ofNat (k : ℕ) : Canon (FieldElement.ofNat k : FieldElement m) :=
  Nat.mod_lt _ (NeZero.pos m)
theorem canon_lit (k : ℕ) : Canon (OfNat.ofNat k : FieldElement m) := canon_ofNat k

theorem canon_sub (x y : FieldElement m) : Canon (x - y) := by
  show ((Int.ofNat x.val - Int.ofNat y.val) % (m : ℤ)).natAbs < m
  have h0 : (m : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne m
  have := Int.emod_lt_of_pos (Int.ofNat x.val - Int.ofNat y.val) (by omega : (0 : ℤ) < m)
  have := Int.emod_nonneg (Int.ofNat x.val - Int.ofNat y.val) h0
  omega

theorem canon_neg (x : FieldElement m) : Canon (-x) := canon_ofNat _

theorem canon_inv (x : FieldElement m) : Canon x⁻¹ := by
  show ((extendedEuclidean x.val m).1 % (m : ℤ)).natAbs < m
  have h0 : (m : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne m
  have := Int.emod_lt_of_pos (extendedEuclidean x.val m).1 (by omega : (0 : ℤ) < m)
  have := Int.emod_nonneg (extendedEuclidean x.val m).1 h0
  omega

theorem canon_pow (x : FieldElement m) (e : ℕ) : Canon (x ^ e) := by
  show Jaune.Nat.powMod x.val e m < m
  rw [Jaune.Nat.powMod_eq]
  split
  · exact NeZero.pos m
  · exact Nat.mod_lt _ (NeZero.pos m)

theorem canon_div (x y : FieldElement m) : Canon (x / y) := canon_mul _ _

omit [NeZero m] in
/-- **On canonical residues, equality is equality in `ZMod m`.** -/
theorem eq_iff {x y : FieldElement m} (hx : Canon x) (hy : Canon y) :
    x = y ↔ fe m x = fe m y := by
  constructor
  · rintro rfl; rfl
  · intro h
    rw [fe, fe, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h
    cases x; cases y; simp_all

omit [NeZero m] in
theorem fe_val {x : FieldElement m} (hx : Canon x) : (fe m x).val = x.val := by
  rw [fe, ZMod.val_natCast, Nat.mod_eq_of_lt hx]

end Canon

end DsigReal.JauneField
