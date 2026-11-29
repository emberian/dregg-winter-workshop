import PanZk.HolMeta.Subst

/-!
The proof system the checker implements, on terms, and its soundness.

`Deriv axs hyps concl` is derivability of a sequent from the sequents `axs`
by the ten OpenTheory rules, with `subst` split into type instantiation
and substitution for free variables, and a weakening rule that enlarges
the hypothesis list. `deriv_sound` says a derivable sequent holds in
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

/-!
## Soundness
-/

/-- A class of models closed under reading types through a substitution and
under revaluing the free variables. `subst` and `absThm` move between its
members. -/
structure MClass where
  mem : Model → Prop
  reindex : ∀ M σ, mem M → mem (M.reindex σ)
  setFvar : ∀ M φ, mem M → mem (M.setFvar φ)

theorem holds_fvFree (M : Model) (name : OTName) (ty : HolType)
    (x : semTy M.var M.op ty) {t : Term} (w : Wt [] t (boolAt 0))
    (hf : fvFree name ty t) :
    Holds (M.setFvar (fvUpdate M.fvar name ty x)) t ↔ Holds M t := by
  rw [holds_of_wt _ w, holds_of_wt M w]
  unfold holds
  rw [denote_fvFree M name ty x w hf ()]
  exact Iff.rfl

theorem holds_instTy (M : Model) (σ : String → HolType) {t : Term}
    (w : Wt [] t (boolAt 0)) :
    Holds M (tmTySubst σ t) ↔ Holds (M.reindex σ) t := by
  rw [holds_of_wt M (wtCast (tySubst_bool σ 0) (instWt σ w)), holds_of_wt _ w,
    holds_inst M σ w]

theorem holds_fvSubst (M : Model) (θ : FvMap) {t : Term} (w : Wt [] t (boolAt 0)) :
    Holds M (fvSubst θ t) ↔ Holds (M.setFvar (fvVal M θ)) t := by
  rw [holds_of_wt M (fvSubstWt θ w), holds_of_wt _ w]
  unfold holds
  rw [denote_fvSubst M θ w ()]
  exact Iff.rfl

/-- A derivable sequent holds in every member of a closed class whose members
all satisfy the axioms. -/
theorem deriv_sound (C : MClass) {axs : List (List Term × Term)}
    (hax : ∀ M, C.mem M → ∀ hs c, (hs, c) ∈ axs → SeqTrue M hs c)
    {hs : List Term} {c : Term} (d : Deriv axs hs c) :
    ∀ M, C.mem M → SeqTrue M hs c := by
  induction d with
  | ax hs c hm _ _ =>
    intro M hM
    exact hax M hM hs c hm
  | refl t α w =>
    intro M _ _
    obtain ⟨w⟩ := w
    exact (holds_semEq M).mpr ⟨w, w, rfl⟩
  | assume t _ =>
    intro M _ hh
    exact hh t List.mem_cons_self
  | eqMp h₁ h₂ l r _ _ ih₁ ih₂ =>
    intro M hM hh
    obtain ⟨wl, wr, he⟩ := (holds_semEq M).mp
      (ih₁ M hM (fun h hm => hh h (List.mem_append_left _ hm)))
    have hl := (holds_of_wt M wl).mp
      (ih₂ M hM (fun h hm => hh h (List.mem_append_right _ hm)))
    refine ⟨wr, ?_⟩
    unfold holds at hl ⊢
    rw [← he]
    exact hl
  | absThm hs l r α name ty d' hfree ih =>
    intro M hM hh
    obtain ⟨⟨w⟩, hb⟩ := deriv_wt d'
    obtain ⟨_, ⟨wl⟩, ⟨wr⟩⟩ := wt_semEq_inv w
    refine (holds_semEq M).mpr
      ⟨Wt.abs [] _ ty α 0 0 (closeWt name ty wl), Wt.abs [] _ ty α 0 0 (closeWt name ty wr), ?_⟩
    simp only [denote]
    funext x
    have hcl := denote_close M name ty x wl ()
    have hcr := denote_close M name ty x wr ()
    simp only [envAppend_nil] at hcl hcr
    refine hcl.trans (Eq.trans ?_ hcr.symm)
    have hM' := C.setFvar M (fvUpdate M.fvar name ty x) hM
    obtain ⟨wl', wr', he⟩ := (holds_semEq _).mp (ih _ hM' (fun h hm =>
      (holds_fvFree M name ty x (Classical.choice (hb h hm)) (hfree h hm)).mpr (hh h hm)))
    rw [denote_unique _ wl wl' (), denote_unique _ wr wr' ()]
    exact he
  | appThm h₁ h₂ f g x y a b _ _ ih₁ ih₂ =>
    intro M hM hh
    obtain ⟨wf, wg, hfg⟩ := (holds_semEq M).mp
      (ih₁ M hM (fun h hm => hh h (List.mem_append_left _ hm)))
    obtain ⟨wx, wy, hxy⟩ := (holds_semEq M).mp
      (ih₂ M hM (fun h hm => hh h (List.mem_append_right _ hm)))
    refine (holds_semEq M).mpr
      ⟨Wt.app [] f x a b 0 0 wf wx, Wt.app [] g y a b 0 0 wg wy, ?_⟩
    simp only [denote]
    rw [hfg, hxy]
  | deduct h₁ h₂ t u d₁ d₂ ih₁ ih₂ =>
    intro M hM hh
    obtain ⟨⟨wt⟩, _⟩ := deriv_wt d₁
    obtain ⟨⟨wu⟩, _⟩ := deriv_wt d₂
    refine (holds_semEq M).mpr ⟨wt, wu, ?_⟩
    show holds M wt () = holds M wu ()
    apply propext
    constructor
    · intro ht
      refine (holds_of_wt M wu).mp (ih₂ M hM ?_)
      intro h hm
      by_cases he : h = t
      · subst he
        exact ⟨wt, ht⟩
      · exact hh h (List.mem_append_right _
          (List.mem_filter.mpr ⟨hm, by simpa using he⟩))
    · intro hu
      refine (holds_of_wt M wt).mp (ih₁ M hM ?_)
      intro h hm
      by_cases he : h = u
      · subst he
        exact ⟨wu, hu⟩
      · exact hh h (List.mem_append_left _
          (List.mem_filter.mpr ⟨hm, by simpa using he⟩))
  | beta bty body cod arg wb wa =>
    intro M _ _
    obtain ⟨wb⟩ := wb
    obtain ⟨wa⟩ := wa
    exact (holds_semEq M).mpr ⟨_, _, beta_sound M wb wa (wt_lc wa) ()⟩
  | instTy hs c σ d' ih =>
    intro M hM hh
    obtain ⟨⟨w⟩, hb⟩ := deriv_wt d'
    exact (holds_instTy M σ w).mpr (ih (M.reindex σ) (C.reindex M σ hM) (fun h hm =>
      (holds_instTy M σ (Classical.choice (hb h hm))).mp (hh _ (List.mem_map_of_mem hm))))
  | instTm hs c θ d' ih =>
    intro M hM hh
    obtain ⟨⟨w⟩, hb⟩ := deriv_wt d'
    exact (holds_fvSubst M θ w).mpr (ih _ (C.setFvar M _ hM) (fun h hm =>
      (holds_fvSubst M θ (Classical.choice (hb h hm))).mp (hh _ (List.mem_map_of_mem hm))))
  | weaken hs hs' c _ hsub _ ih =>
    intro M hM hh
    exact ih M hM (fun h hm => hh h (hsub h hm))

/-- Every model is in the class of all models. With no axioms, a derivable
sequent holds in every standard model. -/
def allModels : MClass where
  mem := fun _ => True
  reindex := fun _ _ _ => trivial
  setFvar := fun _ _ _ => trivial

theorem deriv_sound_pure {hs : List Term} {c : Term} (d : Deriv [] hs c) (M : Model) :
    SeqTrue M hs c :=
  deriv_sound allModels (fun _ _ _ _ hm => by cases hm) d M trivial

end PanZk.HolMeta
