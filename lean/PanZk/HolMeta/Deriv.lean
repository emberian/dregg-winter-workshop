import PanZk.HolMeta.Subst

/-!
The proof system the checker implements, on terms, and its soundness.

`Deriv axs hyps concl` is derivability of a sequent from the sequents `axs`
by the ten OpenTheory rules. `deriv_sound` says a derivable sequent holds in
every model of a class that is closed under type reindexing and under
revaluing the free variables, when every member satisfies `axs`.
-/

namespace PanZk.HolMeta

open PanZk.OpenTheory
open Classical

theorem arrowAt_inj {i j : Nat} {a b c d : HolType} (h : arrowAt i a b = arrowAt j c d) :
    i = j ∧ a = c ∧ b = d := by
  simp only [arrowAt, HolType.mk.injEq, TyKind.op.injEq, List.cons.injEq, and_true,
    true_and] at h
  exact ⟨h.1, h.2.1, h.2.2⟩

/-- A term has one type in a context. -/
theorem wt_unique : {Γ : List HolType} → {t : Term} → {ty₁ ty₂ : HolType} →
    Wt Γ t ty₁ → Wt Γ t ty₂ → ty₁ = ty₂
  | _, _, _, _, .bvar _ _ _ _ _, w₂ => by cases w₂; rfl
  | _, _, _, _, .fvar _ _ _ _, w₂ => by cases w₂; rfl
  | _, _, _, _, .const _ _ _ _ _, w₂ => by cases w₂; rfl
  | _, _, _, _, .app _ _ _ _ _ _ _ _ _, w₂ => by cases w₂; rfl
  | _, _, _, _, .abs _ _ _ _ _ _ _, w₂ => by cases w₂; rfl

/-- The value of a term does not depend on the typing derivation. -/
theorem denote_unique (M : Model) : {Γ : List HolType} → {t : Term} → {ty : HolType} →
    (w₁ w₂ : Wt Γ t ty) → (ρ : Env M.var M.op Γ) → denote M ρ w₁ = denote M ρ w₂
  | _, _, _, .bvar _ _ _ _ _, w₂, ρ => by
    cases w₂
    exact envGet_proof_irrel ρ _ _
  | _, _, _, .fvar _ _ _ _, w₂, _ => by cases w₂; rfl
  | _, _, _, .const _ _ _ _ _, w₂, _ => by cases w₂; rfl
  | _, _, _, .app _ _ _ dom cod iArr _ wf wa, w₂, ρ => by
    cases w₂ with
    | app _ _ _ dom' _ iArr' _ wf' wa' =>
      have h := arrowAt_inj (wt_unique wf wf')
      obtain ⟨hi, hd, _⟩ := h
      subst hi hd
      simp only [denote]
      rw [denote_unique M wf wf' ρ, denote_unique M wa wa' ρ]
  | _, _, _, .abs _ _ bty _ _ _ wb, w₂, ρ => by
    cases w₂ with
    | abs _ _ _ _ _ _ wb' =>
      simp only [denote]
      funext v
      exact denote_unique M wb wb' (envWith bty v ρ)

end PanZk.HolMeta
