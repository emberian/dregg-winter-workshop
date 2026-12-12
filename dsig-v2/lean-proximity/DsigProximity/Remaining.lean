module

public import DsigProximity.JohnsonList

/-!
# What remains: `[CWYZ26]` Theorem 4.10 at the opening's levels, stated over Mathlib

`Dsig.Spine.CWYZ26_AffineBaseFoldSound` assumes, at every fold `j`, the paper's Theorem 4.10 with
bound (4.13) at the level's `(n_j, d_j, A_j)` and the shape's interpolation pair `(m, D)`, in the form
`Dsig.ConcreteSecurity.BinPcsAffine.levelBound n d A m D = some N` (the MCA error is at most
`N / q^2`, `q = 2^320`). `CWYZ26_Thm4_10` states that theorem as a Lean proposition over a finite
field of `2^320` elements, any injective domain, and the paper's definitions (Section 1.1): for
received words `f, g`, a coefficient pair `(α, β)` is *exceptional* when some `P` of degree at most
`d` agrees with `f + (α + β x) g` on at least `A` points and `P` has no admissible witnesses with
agreement loss at most `1` (`F` of degree at most `d`, `G` of degree at most `d - 1`,
`P = F + (α + β X) G`, and at most one point of the agreement set where `F ≠ f` or `G ≠ g`).
Theorem 4.10 says at most `N` of the `q^2` pairs are exceptional.

No formalization of it exists in Mathlib, in `google-deepmind/formal-papers` (PaperLib or any of
its period repositories, as of their 2026-12-11 commits) or in cslib-frontier. Its proof
(Lemmas 4.2, 4.3, 4.5 and 4.7, with Claims 4.8 and 4.9) needs the dimension and degree of algebraic
sets over an algebraic closure, Bézout's inequality for a hyperplane section, the degree of the
image closure of a rational map (`[DKT26]` Lemma A.4), and Hensel lifting with degree bounds on the
coefficients (Lemma 3.11), none of which Mathlib has in a usable form.

The definitions below are those of `Dsig.ConcreteSecurity.BinPcsAffine`, copied with their bodies
unchanged.
-/

@[expose] public section

open Polynomial Finset

namespace DsigProximity

/-- `Dsig.ConcreteSecurity.BinPcsAffine.logField`, unchanged. -/
def logField : Nat := 320

/-- `Dsig.ConcreteSecurity.BinPcsAffine.isqrtGo`, unchanged. -/
def isqrtGo (x : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    if lo + 1 < hi then
      let mid := (lo + hi) / 2
      if mid * mid ≤ x then isqrtGo x fuel mid hi else isqrtGo x fuel lo mid
    else lo

/-- `Dsig.ConcreteSecurity.BinPcsAffine.floorSqrt`, unchanged. -/
def floorSqrt (x : Nat) : Nat := isqrtGo x 256 0 (x + 1)

/-- `Dsig.ConcreteSecurity.BinPcsAffine.ceilSqrt`, unchanged. -/
def ceilSqrt (x : Nat) : Nat :=
  let s := floorSqrt x
  if s * s = x then s else s + 1

/-- `Dsig.ConcreteSecurity.BinPcsAffine.IsCeilSqrt`, unchanged. -/
def IsCeilSqrt (x s : Nat) : Prop := x ≤ s * s ∧ (s = 0 ∨ (s - 1) * (s - 1) < x)

instance (x s : Nat) : Decidable (IsCeilSqrt x s) := by unfold IsCeilSqrt; infer_instance

/-- `Dsig.ConcreteSecurity.BinPcsAffine.powerSums`, unchanged. -/
def powerSums (j : Nat) : Nat × Nat × Nat :=
  (j + 1, j * (j + 1) / 2, j * (j + 1) * (2 * j + 1) / 6)

/-- `Dsig.ConcreteSecurity.BinPcsAffine.interpolationM`, unchanged. -/
def interpolationM (d a m bigD : Nat) : Option Nat :=
  if m * a < bigD + 1 then none
  else
    let bigM := min bigD ((m * a - bigD - 1) / d)
    if 1 ≤ bigM then some bigM else none

/-- `Dsig.ConcreteSecurity.BinPcsAffine.interpolationHolds`, unchanged. -/
def interpolationHolds (n d a m bigD : Nat) : Option Nat :=
  match interpolationM d a m bigD with
  | none => none
  | some bigM =>
    let c := m * a - bigD
    let e := bigD + 1
    let s := powerSums bigM
    let t := powerSums (min (m - 1) bigM)
    if (c + d * e) * s.2.1 + n * (m * e * t.1 + t.2.2) < c * e * s.1 + d * s.2.2 + n * (m + e) * t.2.1
    then some bigM else none

/-- `Dsig.ConcreteSecurity.BinPcsAffine.levelB`, unchanged. -/
def levelB (n d a : Nat) : Nat := (a + ceilSqrt (d * n) + 1) / 2 - 1

/-- `Dsig.ConcreteSecurity.BinPcsAffine.levelBound`, unchanged. -/
def levelBound (n d a m bigD : Nat) : Option Nat :=
  if n < a ∨ 2 ^ 64 < n then none
  else if ¬ IsCeilSqrt (d * n) (ceilSqrt (d * n)) then none
  else
    let b := levelB n d a
    if d + 1 < b ∧ b < a then
      match johnsonList n b (d + 1), interpolationHolds n d a m bigD with
      | some lB, some bigM =>
        some (lB * 2 ^ logField + bigD * bigD +
          ceilDiv (4 * d * d * bigM * bigM * bigD ^ 3 * n * n) ((a - b) * (a - b)))
      | _, _ => none
    else none

/-- `Dsig.ConcreteSecurity.BinPcsAffine.level`, unchanged. -/
def level (w r f c j : Nat) : Option (Nat × Nat × Nat) :=
  let n := 2 ^ (w - j + r)
  let loss := 2 ^ (w - f - j + 1) - 2
  let a0 := ceilDiv (c * n) (2 ^ agreementBits)
  if a0 < loss then none else some (n, 2 ^ (w - j), a0 - loss)

section Exceptional

variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]

/-- `S_{α,β}(P)`: the points where `P` agrees with `f + (α + β x) g`. -/
def affineAgree (dom f g : ι → F) (α β : F) (P : F[X]) : Finset ι :=
  univ.filter fun i => P.eval (dom i) = f i + (α + β * dom i) * g i

/-- `[CWYZ26]` Section 1.1: `F, G` are admissible witnesses for `P = F + (α + β X) G` with
agreement loss at most `s`. -/
def Admissible (dom f g : ι → F) (d s : Nat) (α β : F) (P Fw G : F[X]) : Prop :=
  Fw.natDegree ≤ d ∧ G.natDegree ≤ d - 1 ∧ P = Fw + (C α + C β * X) * G ∧
    #((affineAgree dom f g α β P).filter fun i => Fw.eval (dom i) ≠ f i ∨ G.eval (dom i) ≠ g i) ≤ s

/-- `[CWYZ26]` Definition 3.1 with agreement loss `1`: `(α, β)` occurs in an exceptional triple. -/
def Exceptional (dom f g : ι → F) (d A : Nat) (α β : F) : Prop :=
  ∃ P : F[X], P.natDegree ≤ d ∧ A ≤ #(affineAgree dom f g α β P) ∧
    ¬ ∃ Fw G : F[X], Admissible dom f g d 1 α β P Fw G

end Exceptional

open Classical in
/-- **`[CWYZ26]` Theorem 4.10 at the accounting's bound (unproved here).** Over a field of
`q = 2^320` elements, on any injective domain of `n` points, whenever `levelBound n d A m D` is
`some N` (`n ≤ 2^64`, `A ≤ n`, `d + 1 < B < A`, `B^2 > n (d + 1)`, `M ≥ 1` and (4.5)), at most `N`
of the `q^2` coefficient pairs are exceptional for any received words `f, g`. -/
def CWYZ26_Thm4_10 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F], Fintype.card F = 2 ^ logField →
    ∀ (ι : Type) [Fintype ι] (dom : ι → F), Function.Injective dom →
      ∀ (d A m bigD N : Nat), levelBound (Fintype.card ι) d A m bigD = some N →
        ∀ f g : ι → F, #(univ.filter fun p : F × F => Exceptional dom f g d A p.1 p.2) ≤ N

/-- The hypothesis of `CWYZ26_Thm4_10` is met at a real level: the shipped row with `bitVars = 24`
(`w = 18`, `r = 3`, `f = 9`, `c = 381697`, `(m, D) = (876, 19458)`) at its first fold, `n_1 = 2^20`
points, degree `2^17`, threshold `381187`. -/
theorem row24_level1 : level 18 3 9 381697 1 = some (2 ^ 20, 2 ^ 17, 381187) ∧
    (levelBound (2 ^ 20) (2 ^ 17) 381187 876 19458).isSome = true := by
  decide +kernel

/-- Zero received words have no exceptional pair once `A > d`: a polynomial of degree at most `d`
vanishing at `A` domain points is zero, and `F = G = 0` are admissible. -/
theorem not_exceptional_zero {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F] {dom : ι → F}
    (hdom : Function.Injective dom) {d A : Nat} (hdA : d < A) (α β : F) :
    ¬ Exceptional dom 0 0 d A α β := by
  rintro ⟨P, hP, hA, hno⟩
  have hP0 : P = 0 := by
    classical
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' P
      ((affineAgree dom 0 0 α β P).image dom) ?_ ?_
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      simpa [affineAgree] using hi
    · rw [card_image_of_injective _ hdom]; omega
  exact hno ⟨0, 0, by simp, by simp, by simp [hP0], by simp⟩

end DsigProximity
