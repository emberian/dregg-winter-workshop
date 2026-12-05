import PanZk.HolMeta.Erase
import PanZk.HolMeta.Deriv

/-!
Relabeling constants by a definition environment.

Articles are checked one at a time, and a constant one article defines is
an undefined constant in every article that imports it. `relTm E` gives
each constant named in `E` the provenance `.def (E c)`, whatever provenance
it had, and leaves every other constant, every variable and every type as
it is. The model of definitions reads a `.def` constant by its right-hand
side, so a relabeled term reads an imported constant as the definition its
ancestor gave it.

`deriv_relabel`: derivability is closed under relabeling, provided `=` is
not relabeled. Types are left alone on purpose: two distinct types could
become one, and then a variable that `absThm` needs to be absent from the
hypotheses could appear there.
-/

namespace PanZk.HolMeta

open PanZk.OpenTheory

/-- A definition environment: the canonical right-hand side of each
constant some article defines. -/
abbrev DefEnv := OTName → Option Term

mutual
def relTm (E : DefEnv) : Term → Term
  | .mk i k => .mk i (relTKind E k)
def relTKind (E : DefEnv) : TKind → TKind
  | .const n p ty =>
    match E n with
    | some r => .const n (.def r) ty
    | none => .const n (relCProv E p) ty
  | .fvar n ty => .fvar n ty
  | .bvar i ty => .bvar i ty
  | .app f a ty => .app (relTm E f) (relTm E a) ty
  | .abs bty body ty => .abs bty (relTm E body) ty
def relCProv (E : DefEnv) : CProv → CProv
  | .undef => .undef
  | .def rhs => .def (relTm E rhs)
  | .abs n p => .abs n p
  | .rep n p => .rep n p
end


/-- A relabeled constant node is a constant node with the same name and type. -/
theorem relTm_const (E : DefEnv) (i : Nat) (n : OTName) (p : CProv) (ty : HolType) :
    ∃ p', relTm E (.mk i (.const n p ty)) = .mk i (.const n p' ty) := by
  simp only [relTm, relTKind]
  split
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem relTm_typeOf (E : DefEnv) (t : Term) : (relTm E t).typeOf = t.typeOf := by
  match t with
  | .mk i (.const n p ty) =>
    obtain ⟨p', h⟩ := relTm_const E i n p ty
    rw [h]
    rfl
  | .mk _ (.fvar _ _) => rfl
  | .mk _ (.bvar _ _) => rfl
  | .mk _ (.app _ _ _) => rfl
  | .mk _ (.abs _ _ _) => rfl

/-- Relabeling keeps typing: it changes only constants' provenance. -/
def relWt (E : DefEnv) : {Γ : List HolType} → {t : Term} → {τ : HolType} → Wt Γ t τ →
    Wt Γ (relTm E t) τ
  | _, _, _, .bvar Γ i ty id h => .bvar Γ i ty id h
  | _, _, _, .fvar Γ n ty id => .fvar Γ n ty id
  | _, _, _, .const Γ n p ty id =>
    match h : E n with
    | some r => by
      simp only [relTm, relTKind, h]
      exact .const Γ n (.def r) ty id
    | none => by
      simp only [relTm, relTKind, h]
      exact .const Γ n (relCProv E p) ty id
  | _, _, _, .app Γ f a dom cod iArr id wf wa =>
    .app Γ (relTm E f) (relTm E a) dom cod iArr id (relWt E wf) (relWt E wa)
  | _, _, _, .abs Γ body bty cod iArr id wb =>
    .abs Γ (relTm E body) bty cod iArr id (relWt E wb)

theorem relTm_isBool (E : DefEnv) {t : Term} (h : IsBool t) : IsBool (relTm E t) :=
  h.elim fun w => ⟨relWt E w⟩

theorem relTm_semEq {E : DefEnv} (hE : E eqName = none) (l r : Term) (α : HolType) :
    relTm E (semEqTerm l r α) = semEqTerm (relTm E l) (relTm E r) α := by
  simp [semEqTerm, relTm, relTKind, relCProv, hE]

theorem relTm_mkAppT (E : DefEnv) (f a : Term) (ty : HolType) :
    relTm E (mkAppT f a ty) = mkAppT (relTm E f) (relTm E a) ty := rfl

theorem relTm_mkAbsT (E : DefEnv) (bty : HolType) (body : Term) (cod : HolType) :
    relTm E (mkAbsT bty body cod) = mkAbsT bty (relTm E body) cod := rfl

theorem relTm_closeFv (E : DefEnv) (n : OTName) (ty : HolType) :
    (t : Term) → (k : Nat) → relTm E (closeFv k n ty t) = closeFv k n ty (relTm E t)
  | .mk i (.const c p cty), k => by
    obtain ⟨p', h⟩ := relTm_const E i c p cty
    rw [h]
    simp only [closeFv]
    exact h
  | .mk _ (.fvar m mty), k => by
    simp only [closeFv, relTm, relTKind]
    split <;> simp only [relTm, relTKind]
  | .mk _ (.bvar _ _), _ => by simp only [closeFv, relTm, relTKind]
  | .mk _ (.app f a _), k => by
    simp only [closeFv, relTm, relTKind, relTm_closeFv E n ty f k, relTm_closeFv E n ty a k]
  | .mk _ (.abs _ body _), k => by
    simp only [closeFv, relTm, relTKind, relTm_closeFv E n ty body (k + 1)]

theorem relTm_termSubst (E : DefEnv) (x : Term) :
    (t : Term) → (k : Nat) → relTm E (termSubst k x t) = termSubst k (relTm E x) (relTm E t)
  | .mk i (.const c p cty), k => by
    obtain ⟨p', h⟩ := relTm_const E i c p cty
    rw [h]
    simp only [termSubst]
    exact h
  | .mk _ (.fvar _ _), _ => by simp only [termSubst, relTm, relTKind]
  | .mk _ (.bvar j _), k => by
    simp only [termSubst, relTm, relTKind]
    split
    · rfl
    · split <;> simp only [relTm, relTKind]
  | .mk _ (.app f a _), k => by
    simp only [termSubst, relTm, relTKind, relTm_termSubst E x f k, relTm_termSubst E x a k]
  | .mk _ (.abs _ body _), k => by
    simp only [termSubst, relTm, relTKind, relTm_termSubst E x body (k + 1)]

theorem relTm_tmTySubst (E : DefEnv) (σ : String → HolType) :
    (t : Term) → relTm E (tmTySubst σ t) = tmTySubst σ (relTm E t)
  | .mk i (.const c p cty) => by
    simp only [tmTySubst, relTm, relTKind]
    split <;> rfl
  | .mk _ (.fvar _ _) => by simp only [tmTySubst, relTm, relTKind]
  | .mk _ (.bvar _ _) => by simp only [tmTySubst, relTm, relTKind]
  | .mk _ (.app f a _) => by
    simp only [tmTySubst, relTm, relTKind, relTm_tmTySubst E σ f, relTm_tmTySubst E σ a]
  | .mk _ (.abs _ body _) => by
    simp only [tmTySubst, relTm, relTKind, relTm_tmTySubst E σ body]

/-- The relabeled substitution. -/
def relFv (E : DefEnv) (θ : FvMap) : FvMap := fun n ty =>
  (θ n ty).map fun p => ⟨relTm E p.1, relWt E p.2⟩

theorem relTm_fvSubst (E : DefEnv) (θ : FvMap) :
    (t : Term) → relTm E (fvSubst θ t) = fvSubst (relFv E θ) (relTm E t)
  | .mk i (.const c p cty) => by
    obtain ⟨p', h⟩ := relTm_const E i c p cty
    rw [h]
    simp only [fvSubst]
    exact h
  | .mk _ (.fvar m mty) => by
    simp only [fvSubst, relTm, relTKind, relFv]
    cases θ m mty <;> simp only [Option.map, relTm, relTKind]
  | .mk _ (.bvar _ _) => by simp only [fvSubst, relTm, relTKind]
  | .mk _ (.app f a _) => by
    simp only [fvSubst, relTm, relTKind, relTm_fvSubst E θ f, relTm_fvSubst E θ a]
  | .mk _ (.abs _ body _) => by
    simp only [fvSubst, relTm, relTKind, relTm_fvSubst E θ body]

theorem fvFree_relTm (E : DefEnv) (n : OTName) (ty : HolType) :
    (t : Term) → fvFree n ty t → fvFree n ty (relTm E t)
  | .mk i (.const c p cty), _ => by
    obtain ⟨p', h⟩ := relTm_const E i c p cty
    rw [h]
    trivial
  | .mk _ (.fvar _ _), h => h
  | .mk _ (.bvar _ _), h => h
  | .mk _ (.app f a _), h =>
    show fvFree n ty (relTm E f) ∧ fvFree n ty (relTm E a) from
      ⟨fvFree_relTm E n ty f h.1, fvFree_relTm E n ty a h.2⟩
  | .mk _ (.abs _ body _), h =>
    show True ∧ fvFree n ty (relTm E body) from ⟨trivial, fvFree_relTm E n ty body h.2⟩

/-- A relabeled sequent. -/
def relSeq (E : DefEnv) (q : List Term × Term) : List Term × Term :=
  (q.1.map (relTm E), relTm E q.2)

/-- Derivability is closed under relabeling constants, when `=` is not
relabeled. -/
theorem deriv_relabel {E : DefEnv} (hE : E eqName = none) {axs : List (List Term × Term)}
    {hs : List Term} {c : Term} (d : Deriv axs hs c) :
    Deriv (axs.map (relSeq E)) (hs.map (relTm E)) (relTm E c) := by
  induction d with
  | ax hs c hm hc hh =>
    exact Deriv.ax _ _ (List.mem_map_of_mem (f := relSeq E) hm) (relTm_isBool E hc)
      (fun h hm' => by
        obtain ⟨h', hm'', rfl⟩ := List.mem_map.mp hm'
        exact relTm_isBool E (hh h' hm''))
  | refl t α w =>
    rw [relTm_semEq hE]
    exact Deriv.refl _ _ (w.elim fun w => ⟨relWt E w⟩)
  | assume t w => exact Deriv.assume _ (relTm_isBool E w)
  | eqMp h₁ h₂ l r _ _ ih₁ ih₂ =>
    rw [relTm_semEq hE] at ih₁
    rw [List.map_append]
    exact Deriv.eqMp _ _ _ _ ih₁ ih₂
  | absThm hs l r α name ty _ hf ih =>
    rw [relTm_semEq hE] at ih
    rw [relTm_semEq hE, relTm_mkAbsT, relTm_mkAbsT, relTm_closeFv, relTm_closeFv]
    exact Deriv.absThm _ _ _ _ _ _ ih (fun h hm => by
      obtain ⟨h', hm', rfl⟩ := List.mem_map.mp hm
      exact fvFree_relTm E name ty h' (hf h' hm'))
  | appThm h₁ h₂ f g x y a b _ _ ih₁ ih₂ =>
    rw [relTm_semEq hE] at ih₁ ih₂
    rw [relTm_semEq hE, relTm_mkAppT, relTm_mkAppT, List.map_append]
    exact Deriv.appThm _ _ _ _ _ _ _ _ ih₁ ih₂
  | deduct h₁ h₂ t u d₁ d₂ ih₁ ih₂ =>
    rw [relTm_semEq hE]
    refine Deriv.weaken _ _ _ (Deriv.deduct _ _ _ _ ih₁ ih₂) ?_ ?_
    · intro h hm
      rw [List.map_append]
      rcases List.mem_append.mp hm with hm | hm
      · obtain ⟨hm, hne⟩ := List.mem_filter.mp hm
        obtain ⟨h', hm', rfl⟩ := List.mem_map.mp hm
        refine List.mem_append_left _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨hm', ?_⟩))
        simp only [decide_eq_true_eq] at hne ⊢
        exact fun he => hne (he ▸ rfl)
      · obtain ⟨hm, hne⟩ := List.mem_filter.mp hm
        obtain ⟨h', hm', rfl⟩ := List.mem_map.mp hm
        refine List.mem_append_right _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨hm', ?_⟩))
        simp only [decide_eq_true_eq] at hne ⊢
        exact fun he => hne (he ▸ rfl)
    · intro h hm
      obtain ⟨h', hm', rfl⟩ := List.mem_map.mp hm
      have hb := (deriv_wt (Deriv.deduct _ _ _ _ d₁ d₂)).2 h' hm'
      exact relTm_isBool E hb
  | beta bty body cod arg wb wa =>
    rw [relTm_semEq hE, relTm_mkAppT, relTm_mkAbsT, relTm_termSubst]
    exact Deriv.beta _ _ _ _ (wb.elim fun w => ⟨relWt E w⟩) (wa.elim fun w => ⟨relWt E w⟩)
  | instTy hs c σ _ ih =>
    rw [relTm_tmTySubst, List.map_map]
    have : (relTm E ∘ tmTySubst σ) = (tmTySubst σ ∘ relTm E) := funext (relTm_tmTySubst E σ)
    rw [this, ← List.map_map]
    exact Deriv.instTy _ _ σ ih
  | instTm hs c θ _ ih =>
    rw [relTm_fvSubst, List.map_map]
    have : (relTm E ∘ fvSubst θ) = (fvSubst (relFv E θ) ∘ relTm E) :=
      funext (relTm_fvSubst E θ)
    rw [this, ← List.map_map]
    exact Deriv.instTm _ _ _ ih
  | weaken hs hs' c _ hsub hb ih =>
    refine Deriv.weaken _ _ _ ih (fun h hm => ?_) (fun h hm => ?_)
    · obtain ⟨h', hm', rfl⟩ := List.mem_map.mp hm
      exact List.mem_map_of_mem (hsub h' hm')
    · obtain ⟨h', hm', rfl⟩ := List.mem_map.mp hm
      exact relTm_isBool E (hb h' hm')

end PanZk.HolMeta
