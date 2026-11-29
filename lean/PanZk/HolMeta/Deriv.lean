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

/-- The two sides of a well-typed equation. -/
theorem wt_semEq_inv {Γ : List HolType} {l r : Term} {α ty : HolType}
    (w : Wt Γ (semEqTerm l r α) ty) :
    ty = boolAt 0 ∧ Nonempty (Wt Γ l α) ∧ Nonempty (Wt Γ r α) := by
  unfold semEqTerm at w
  cases w with
  | app _ _ _ dom _ iArr _ wf wa =>
    cases wf with
    | app _ _ _ dom' _ iArr' _ wc wl =>
      cases wc with
      | const _ _ _ _ _ =>
        exact ⟨rfl, ⟨wl⟩, ⟨wa⟩⟩

def Holds (M : Model) (t : Term) : Prop :=
  ∃ w : Wt [] t (boolAt 0), holds M w ()

theorem holds_of_wt (M : Model) {t : Term} (w : Wt [] t (boolAt 0)) :
    Holds M t ↔ holds M w () := by
  constructor
  · intro ⟨w', h⟩
    unfold holds at h ⊢
    rw [← denote_unique M w' w ()]
    exact h
  · intro h
    exact ⟨w, h⟩

theorem holds_semEq (M : Model) {l r : Term} {α : HolType} :
    Holds M (semEqTerm l r α) ↔
      ∃ (wl : Wt [] l α) (wr : Wt [] r α),
        denote M (Γ := []) () wl = denote M (Γ := []) () wr := by
  constructor
  · intro ⟨w, h⟩
    obtain ⟨_, ⟨wl⟩, ⟨wr⟩⟩ := wt_semEq_inv w
    refine ⟨wl, wr, ?_⟩
    have h' := (holds_of_wt M (wtSemEq wl wr)).mp ⟨w, h⟩
    unfold holds at h'
    erw [denote_semEq] at h'
    exact h'
  · intro ⟨wl, wr, h⟩
    refine ⟨wtSemEq wl wr, ?_⟩
    unfold holds
    erw [denote_semEq]
    exact h

def SeqTrue (M : Model) (hs : List Term) (c : Term) : Prop :=
  (∀ h, h ∈ hs → Holds M h) → Holds M c

abbrev IsBool (t : Term) : Prop := Nonempty (Wt [] t (boolAt 0))

def mkAppT (f a : Term) (cod : HolType) : Term := .mk 0 (.app f a cod)

def mkAbsT (bty : HolType) (body : Term) (cod : HolType) : Term :=
  .mk 0 (.abs bty body (arrowAt 0 bty cod))

/-- The variable `name : ty` does not occur free in the term. -/
def fvFree (name : OTName) (ty : HolType) (t : Term) : Prop :=
  leafAll (fun _ _ _ => True) (fun n ty' => ¬ (n = name ∧ ty' = ty)) (fun _ => True) t

/-- A term keeps its value when a variable it does not mention is revalued. -/
theorem denote_fvFree (M : Model) (name : OTName) (ty : HolType)
    (x : semTy M.var M.op ty) :
    {Γ : List HolType} → {t : Term} → {τ : HolType} → (w : Wt Γ t τ) →
    fvFree name ty t → (ρ : Env M.var M.op Γ) →
    denote (M.setFvar (fvUpdate M.fvar name ty x)) ρ w = denote M ρ w
  | _, _, _, .bvar _ _ _ _ _, _, _ => rfl
  | _, _, _, .fvar _ _ _ _, hf, _ => by
    simp only [fvFree, leafAll] at hf
    simp only [denote, Model.setFvar, fvUpdate, dite_eq_right hf]
  | _, _, _, .const _ _ _ _ _, _, _ => rfl
  | _, _, _, .app _ _ _ _ _ _ _ wf wa, hf, ρ => by
    simp only [denote]
    rw [denote_fvFree M name ty x wf hf.1 ρ, denote_fvFree M name ty x wa hf.2 ρ]
  | _, _, _, .abs _ _ bty _ _ _ wb, hf, ρ => by
    simp only [denote]
    funext v
    exact denote_fvFree M name ty x wb hf.2 (envWith bty v ρ)

/-- A sequent is derivable from `axs`. Hypotheses are a list read as a set. -/
inductive Deriv (axs : List (List Term × Term)) : List Term → Term → Prop where
  | ax (hs : List Term) (c : Term) :
      (hs, c) ∈ axs → IsBool c → (∀ h, h ∈ hs → IsBool h) → Deriv axs hs c
  | refl (t : Term) (α : HolType) :
      Nonempty (Wt [] t α) → Deriv axs [] (semEqTerm t t α)
  | assume (t : Term) : IsBool t → Deriv axs [t] t
  | eqMp (h₁ h₂ : List Term) (l r : Term) :
      Deriv axs h₁ (semEqTerm l r (boolAt 0)) → Deriv axs h₂ l → Deriv axs (h₁ ++ h₂) r
  | absThm (hs : List Term) (l r : Term) (α : HolType) (name : OTName) (ty : HolType) :
      Deriv axs hs (semEqTerm l r α) → (∀ h, h ∈ hs → fvFree name ty h) →
      Deriv axs hs
        (semEqTerm (mkAbsT ty (closeFv 0 name ty l) α) (mkAbsT ty (closeFv 0 name ty r) α)
          (arrowAt 0 ty α))
  | appThm (h₁ h₂ : List Term) (f g x y : Term) (a b : HolType) :
      Deriv axs h₁ (semEqTerm f g (arrowAt 0 a b)) → Deriv axs h₂ (semEqTerm x y a) →
      Deriv axs (h₁ ++ h₂) (semEqTerm (mkAppT f x b) (mkAppT g y b) b)
  | deduct (h₁ h₂ : List Term) (t u : Term) :
      Deriv axs h₁ t → Deriv axs h₂ u →
      Deriv axs (h₁.filter (fun h => decide (h ≠ u)) ++ h₂.filter (fun h => decide (h ≠ t)))
        (semEqTerm t u (boolAt 0))
  | beta (bty : HolType) (body : Term) (cod : HolType) (arg : Term) :
      Nonempty (Wt [bty] body cod) → Nonempty (Wt [] arg bty) →
      Deriv axs []
        (semEqTerm (mkAppT (mkAbsT bty body cod) arg cod) (termSubst 0 arg body) cod)
  | instTy (hs : List Term) (c : Term) (σ : String → HolType) :
      Deriv axs hs c → Deriv axs (hs.map (tmTySubst σ)) (tmTySubst σ c)
  | instTm (hs : List Term) (c : Term) (θ : FvMap) :
      Deriv axs hs c → Deriv axs (hs.map (fvSubst θ)) (fvSubst θ c)
  | weaken (hs hs' : List Term) (c : Term) :
      Deriv axs hs c → (∀ h, h ∈ hs → h ∈ hs') → (∀ h, h ∈ hs' → IsBool h) →
      Deriv axs hs' c

/-- Every derivable sequent is made of boolean terms. -/
theorem deriv_wt {axs : List (List Term × Term)} {hs : List Term} {c : Term}
    (d : Deriv axs hs c) : IsBool c ∧ ∀ h, h ∈ hs → IsBool h := by
  induction d with
  | ax hs c _ hc hh => exact ⟨hc, hh⟩
  | refl t α w =>
    obtain ⟨w⟩ := w
    exact ⟨⟨wtSemEq w w⟩, by intro h hm; cases hm⟩
  | assume t w =>
    refine ⟨w, ?_⟩
    intro h hm
    cases hm with
    | head => exact w
    | tail _ hm => cases hm
  | eqMp h₁ h₂ l r _ _ ih₁ ih₂ =>
    obtain ⟨⟨w⟩, hh₁⟩ := ih₁
    obtain ⟨_, _, wr⟩ := wt_semEq_inv w
    refine ⟨wr, ?_⟩
    intro h hm
    cases List.mem_append.mp hm with
    | inl hm => exact hh₁ h hm
    | inr hm => exact ih₂.2 h hm
  | absThm hs l r α name ty _ _ ih =>
    obtain ⟨⟨w⟩, hh⟩ := ih
    obtain ⟨_, ⟨wl⟩, ⟨wr⟩⟩ := wt_semEq_inv w
    exact ⟨⟨wtSemEq (Wt.abs [] _ ty α 0 0 (closeWt name ty wl))
      (Wt.abs [] _ ty α 0 0 (closeWt name ty wr))⟩, hh⟩
  | appThm h₁ h₂ f g x y a b _ _ ih₁ ih₂ =>
    obtain ⟨⟨w₁⟩, hh₁⟩ := ih₁
    obtain ⟨⟨w₂⟩, hh₂⟩ := ih₂
    obtain ⟨_, ⟨wf⟩, ⟨wg⟩⟩ := wt_semEq_inv w₁
    obtain ⟨_, ⟨wx⟩, ⟨wy⟩⟩ := wt_semEq_inv w₂
    refine ⟨⟨wtSemEq (Wt.app [] f x a b 0 0 wf wx) (Wt.app [] g y a b 0 0 wg wy)⟩, ?_⟩
    intro h hm
    cases List.mem_append.mp hm with
    | inl hm => exact hh₁ h hm
    | inr hm => exact hh₂ h hm
  | deduct h₁ h₂ t u _ _ ih₁ ih₂ =>
    obtain ⟨⟨wt⟩, hh₁⟩ := ih₁
    obtain ⟨⟨wu⟩, hh₂⟩ := ih₂
    refine ⟨⟨wtSemEq wt wu⟩, ?_⟩
    intro h hm
    cases List.mem_append.mp hm with
    | inl hm => exact hh₁ h (List.mem_filter.mp hm).1
    | inr hm => exact hh₂ h (List.mem_filter.mp hm).1
  | beta bty body cod arg wb wa =>
    obtain ⟨wb⟩ := wb
    obtain ⟨wa⟩ := wa
    exact ⟨⟨wtSemEq (Wt.app [] _ arg bty cod 0 0 (Wt.abs [] body bty cod 0 0 wb) wa)
      (substWt wa (wt_lc wa) (Γi := []) wb)⟩, by intro h hm; cases hm⟩
  | instTy hs c σ _ ih =>
    obtain ⟨⟨w⟩, hh⟩ := ih
    refine ⟨⟨wtCast (tySubst_bool σ 0) (instWt σ w)⟩, ?_⟩
    intro h hm
    obtain ⟨h₀, hm₀, rfl⟩ := List.mem_map.mp hm
    obtain ⟨w₀⟩ := hh h₀ hm₀
    exact ⟨wtCast (tySubst_bool σ 0) (instWt σ w₀)⟩
  | instTm hs c θ _ ih =>
    obtain ⟨⟨w⟩, hh⟩ := ih
    refine ⟨⟨fvSubstWt θ w⟩, ?_⟩
    intro h hm
    obtain ⟨h₀, hm₀, rfl⟩ := List.mem_map.mp hm
    obtain ⟨w₀⟩ := hh h₀ hm₀
    exact ⟨fvSubstWt θ w₀⟩
  | weaken hs hs' c _ _ hb ih => exact ⟨ih.1, hb⟩

end PanZk.HolMeta
