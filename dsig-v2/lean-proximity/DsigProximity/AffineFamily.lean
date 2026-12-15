module

public import DsigProximity.Remaining

/-!
# A sufficient family agreement condition for the affine fold

For a received word `f + α g + β (x g)`, consider the *entire* set S on
which it agrees with a degree ≤ d candidate P. Suppose three degree ≤ d
polynomials simultaneously match f, g and x g on S. When S has more than
d + 1 points this already implies zero-loss affine admissibility. Even the
decomposition of P follows by interpolation.

This is a conditional reduction. It gives no estimate for the probability
of family agreement. In particular, agreement on some other large subset
does not supply the hypothesis about S.
-/

@[expose] public section

open Polynomial Finset

namespace DsigProximity

variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]
    {dom f g : ι → F} {d A : ℕ} {α β : F} {P Fw G H : F[X]}

/-- Simultaneous agreement with three received words on the full agreement
set of this particular candidate. All three degree bounds are identical. -/
def FamilyAgreement (dom f g : ι → F) (d : ℕ) (α β : F) (P Fw G H : F[X]) : Prop :=
  Fw.natDegree ≤ d ∧ G.natDegree ≤ d ∧ H.natDegree ≤ d ∧
    ∀ i ∈ affineAgree dom f g α β P,
      Fw.eval (dom i) = f i ∧ G.eval (dom i) = g i ∧ H.eval (dom i) = dom i * g i

/-- Injectivity turns the index count into an evaluation-point count.
In particular H cannot have degree ≤ d unless G loses one degree or is zero. -/
theorem FamilyAgreement.aligned (h : FamilyAgreement dom f g d α β P Fw G H)
    (hinj : Function.Injective dom) (hsize : d + 1 < #(affineAgree dom f g α β P)) :
    H = X * G ∧ G.natDegree ≤ d - 1 := by
  classical
  obtain ⟨_, hG, hH, heval⟩ := h
  have eq : H = X * G := by
    refine Polynomial.eq_of_natDegree_lt_card_of_eval_eq' H (X * G)
      ((affineAgree dom f g α β P).image dom) ?_ ?_
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      obtain ⟨_, hg, hh⟩ := heval i hi
      rw [hh, eval_mul, eval_X, hg]
    · have hdeg : (X * G).natDegree ≤ 1 + d :=
        natDegree_mul_le_of_le (by simp) hG
      rw [card_image_of_injective _ hinj]
      omega
  refine ⟨eq, ?_⟩
  by_cases hzero : G = 0
  · simp [hzero]
  · rw [eq, natDegree_X_mul hzero] at hH
    omega

/-- No agreement loss and no assumption that the family interpolants
already combine to P. This works even for α = 0 or β = 0. -/
theorem FamilyAgreement.admissible (h : FamilyAgreement dom f g d α β P Fw G H)
    (hinj : Function.Injective dom) (hsize : d + 1 < #(affineAgree dom f g α β P))
    (hP : P.natDegree ≤ d) (s : ℕ) : Admissible dom f g d s α β P Fw G := by
  classical
  obtain ⟨hX, hdeg⟩ := h.aligned hinj hsize
  obtain ⟨hFw, hG, hH, heval⟩ := h
  refine ⟨hFw, hdeg, ?_, ?_⟩
  · rw [add_mul, mul_assoc (C β), ← hX]
    refine Polynomial.eq_of_natDegree_lt_card_of_eval_eq' _ _
      ((affineAgree dom f g α β P).image dom) ?_ ?_
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      obtain ⟨hf, hg, hh⟩ := heval i hi
      have hp := (mem_filter.mp hi).2
      simp only [eval_add, eval_mul, eval_C, hf, hg, hh, hp, add_mul, mul_assoc]
    · have hdeg' : (Fw + (C α * G + C β * H)).natDegree ≤ d :=
        (natDegree_add_le _ _).trans (max_le hFw ((natDegree_add_le _ _).trans
          (max_le ((natDegree_C_mul_le _ _).trans hG) ((natDegree_C_mul_le _ _).trans hH))))
      rw [card_image_of_injective _ hinj]
      omega
  · suffices #(filter (fun i => Fw.eval (dom i) ≠ f i ∨ G.eval (dom i) ≠ g i)
        (affineAgree dom f g α β P)) = 0 by omega
    rw [card_eq_zero, filter_eq_empty_iff]
    intro i hi
    obtain ⟨hf, hg, _⟩ := heval i hi
    simp [hf, hg]

/-- The family analogue of `Exceptional`. A single offending candidate
suffices, so an estimate about only one preferred decoder is insufficient. -/
def FamilyExceptional (dom f g : ι → F) (d A : ℕ) (α β : F) : Prop :=
  ∃ P : F[X], P.natDegree ≤ d ∧ A ≤ #(affineAgree dom f g α β P) ∧
    ¬ ∃ Fw G H, FamilyAgreement dom f g d α β P Fw G H

theorem Exceptional.family (bad : Exceptional dom f g d A α β)
    (hinj : Function.Injective dom) (hA : d + 1 < A) :
    FamilyExceptional dom f g d A α β := by
  obtain ⟨Q, hQ, hsize, hno⟩ := bad
  refine ⟨Q, hQ, hsize, ?_⟩
  rintro ⟨U, V, W, h⟩
  exact hno ⟨U, V, h.admissible hinj (lt_of_lt_of_le hA hsize) hQ 1⟩

open Classical in
/-- Transfer any upper bound on exceptional coefficient pairs for the family
to the exceptional pairs used by the affine opening, without a union factor. -/
theorem card_exceptional_le_family [Fintype F]
    (hinj : Function.Injective dom) (hA : d + 1 < A) (f g : ι → F) :
    #(univ.filter fun p : F × F => Exceptional dom f g d A p.1 p.2) ≤
    #(univ.filter fun p : F × F => FamilyExceptional dom f g d A p.1 p.2) := by
  apply card_le_card
  intro p hp
  obtain ⟨hu, bad⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hu, bad.family hinj hA⟩

/-- A live family over every field. For f = g = 1 any candidate agreeing
on more than d + 1 points is exactly the corresponding affine polynomial. -/
theorem affine_candidate_one (hinj : Function.Injective dom)
    (hd : 1 ≤ d) (hsize : d + 1 < #(affineAgree dom 1 1 α β P)) (hP : P.natDegree ≤ d) :
    P = 1 + (C α + C β * X) := by
  have h : FamilyAgreement dom 1 1 d α β P 1 1 X := by
    simp [FamilyAgreement, hd]
  simpa using (h.admissible hinj hsize hP 0).2.2.1

/-- At exactly d + 1 points alignment can fail. On 0 and 1 the word x·x
is matched by X although X and X² are distinct polynomials. -/
theorem alignment_boundary (K : Type*) [Field K] [DecidableEq K] :
    let points : Bool → K := fun b => if b then 1 else 0
    Function.Injective points ∧ #(affineAgree points 0 points 1 0 X) = 2 ∧
      FamilyAgreement points 0 points 1 1 0 X 0 X X ∧ (X : K[X]).natDegree > 1 - 1 := by
  refine ⟨?_, ?_, ?_, by simp⟩
  · intro b b'
    cases b <;> cases b' <;> simp
  · simp [affineAgree]
  · refine ⟨by simp, by simp, by simp, ?_⟩
    intro b _
    cases b <;> simp

end DsigProximity
