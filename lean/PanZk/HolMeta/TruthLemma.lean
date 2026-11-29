import PanZk.HolMeta.TermModel

/-!
The truth lemma.

In the term model, under a valuation that sends each variable to the class
of a closed term, a term denotes the class of its normal form with those
terms substituted for the free variables and representatives of the
environment substituted for the bound indices. The normal form sets node
identifiers to zero and replaces an application or abstraction at an arrow
with a nonzero identifier by the fixed element, which is what the model
does with them. For a term with no such node it is the term itself.

The abstraction case is where the witnesses are used: the model picks some
body that represents the function, and the witness axiom for that body and
the term's own makes the two abstractions equal in `M`.
-/

namespace PanZk.HolMeta

open PanZk.OpenTheory
open Classical

/-!
## Substituting closed terms for all free indices
-/

def msubAt (d : Nat) (us : List Term) : Term → Term
  | .mk id (.bvar i ty) =>
    if i < d then .mk id (.bvar i ty) else (us[i - d]?).getD (.mk id (.bvar i ty))
  | .mk id (.fvar n ty) => .mk id (.fvar n ty)
  | .mk id (.const n p ty) => .mk id (.const n p ty)
  | .mk id (.app f a ty) => .mk id (.app (msubAt d us f) (msubAt d us a) ty)
  | .mk id (.abs bty body ty) => .mk id (.abs bty (msubAt (d + 1) us body) ty)

theorem lcAt_mono : (t : Term) → {k k' : Nat} → k ≤ k' → lcAt k t = true → lcAt k' t = true
  | .mk _ (.bvar i _), k, k', hk, h => by
    simp only [lcAt, decide_eq_true_eq] at h ⊢
    omega
  | .mk _ (.fvar _ _), _, _, _, _ => rfl
  | .mk _ (.const _ _ _), _, _, _, _ => rfl
  | .mk _ (.app f a _), k, k', hk, h => by
    simp only [lcAt, Bool.and_eq_true] at h ⊢
    exact ⟨lcAt_mono f hk h.1, lcAt_mono a hk h.2⟩
  | .mk _ (.abs _ body _), k, k', hk, h => by
    simp only [lcAt] at h ⊢
    exact lcAt_mono body (Nat.succ_le_succ hk) h

theorem msub_closed (us : List Term) : (t : Term) → (d : Nat) → lcAt d t = true →
    msubAt d us t = t
  | .mk _ (.bvar i _), d, h => by
    simp only [lcAt, decide_eq_true_eq] at h
    simp [msubAt, h]
  | .mk _ (.fvar _ _), _, _ => rfl
  | .mk _ (.const _ _ _), _, _ => rfl
  | .mk _ (.app f a _), d, h => by
    simp only [lcAt, Bool.and_eq_true] at h
    simp only [msubAt, msub_closed us f d h.1, msub_closed us a d h.2]
  | .mk _ (.abs _ body _), d, h => by
    simp only [lcAt] at h
    simp only [msubAt, msub_closed us body (d + 1) h]

theorem termSubst_closed (x : Term) : (t : Term) → (d : Nat) → lcAt d t = true →
    termSubst d x t = t
  | .mk _ (.bvar i _), d, h => by
    simp only [lcAt, decide_eq_true_eq] at h
    have h₁ : i ≠ d := by omega
    have h₂ : ¬ d < i := by omega
    simp [termSubst, h₁, h₂]
  | .mk _ (.fvar _ _), _, _ => rfl
  | .mk _ (.const _ _ _), _, _ => rfl
  | .mk _ (.app f a _), d, h => by
    simp only [lcAt, Bool.and_eq_true] at h
    simp only [termSubst, termSubst_closed x f d h.1, termSubst_closed x a d h.2]
  | .mk _ (.abs _ body _), d, h => by
    simp only [lcAt] at h
    simp only [termSubst, termSubst_closed x body (d + 1) h]

/-- Substituting for all indices at once is substituting for the rest and
then for the first. -/
theorem msub_cons (x : Term) (us : List Term) (hus : ∀ u, u ∈ us → lcAt 0 u = true) :
    (t : Term) → (d : Nat) → lcAt (d + 1 + us.length) t = true →
    msubAt d (x :: us) t = termSubst d x (msubAt (d + 1) us t)
  | .mk id (.bvar i ty), d, h => by
    simp only [lcAt, decide_eq_true_eq] at h
    by_cases h₁ : i < d
    · have h₂ : i < d + 1 := by omega
      have h₃ : i ≠ d := by omega
      have h₄ : ¬ d < i := by omega
      simp [msubAt, termSubst, h₁, h₂, h₃, h₄]
    · by_cases h₂ : i = d
      · subst h₂
        simp [msubAt, termSubst]
      · have h₃ : ¬ i < d + 1 := by omega
        have hidx : i - d = (i - (d + 1)) + 1 := by omega
        have hlt : i - (d + 1) < us.length := by omega
        have hget : us[i - (d + 1)]? = some us[i - (d + 1)] := List.getElem?_eq_getElem hlt
        simp only [msubAt, h₁, h₃, if_false, hidx, List.getElem?_cons_succ, hget,
          Option.getD_some]
        exact (termSubst_closed x _ d
          (lcAt_mono _ (Nat.zero_le d) (hus _ (List.getElem_mem hlt)))).symm
  | .mk _ (.fvar _ _), _, _ => rfl
  | .mk _ (.const _ _ _), _, _ => rfl
  | .mk _ (.app f a _), d, h => by
    simp only [lcAt, Bool.and_eq_true] at h
    simp only [msubAt, termSubst, msub_cons x us hus f d h.1, msub_cons x us hus a d h.2]
  | .mk _ (.abs _ body _), d, h => by
    simp only [lcAt] at h
    have h' : lcAt (d + 1 + 1 + us.length) body = true := by
      have : d + 1 + us.length + 1 = d + 1 + 1 + us.length := by omega
      rw [← this]
      exact h
    simp only [msubAt, termSubst, msub_cons x us hus body (d + 1) h']

theorem idZero_msub (us : List Term) (hus : ∀ u, u ∈ us → IdZero u) :
    (t : Term) → (d : Nat) → IdZero t → IdZero (msubAt d us t)
  | .mk id (.bvar i ty), d, hz => by
    simp only [msubAt]
    split
    · exact hz
    · cases hg : us[i - d]? with
      | none => simpa using hz
      | some u => simpa using hus u (List.mem_of_getElem? hg)
  | .mk _ (.fvar _ _), _, hz => hz
  | .mk _ (.const _ _ _), _, hz => hz
  | .mk _ (.app f a _), d, hz =>
    ⟨hz.1, idZero_msub us hus f d hz.2.1, idZero_msub us hus a d hz.2.2⟩
  | .mk _ (.abs _ body _), d, hz => ⟨hz.1, idZero_msub us hus body (d + 1) hz.2⟩

/-- The terms of an environment of closed terms. -/
def envTerms : (Γ : List HolType) → EnvD CT Γ → List Term
  | [], _ => []
  | _ :: Γ, ρ => ρ.1.1 :: envTerms Γ ρ.2

theorem envTerms_get : (Γ : List HolType) → (ρ : EnvD CT Γ) → (i : Nat) → (ty : HolType) →
    (h : Γ[i]? = some ty) → (envTerms Γ ρ)[i]? = some (gEnvGet Γ ρ i ty h).1
  | [], _, _, _, h => by simp at h
  | a :: Γ, ρ, 0, ty, h => by
    have hty : a = ty := by simpa using h
    subst hty
    rfl
  | _ :: Γ, ρ, i + 1, ty, h => envTerms_get Γ ρ.2 i ty (List.getElem?_cons_succ ▸ h)

theorem envTerms_idZero : (Γ : List HolType) → (ρ : EnvD CT Γ) →
    ∀ u, u ∈ envTerms Γ ρ → IdZero u
  | [], _, _, h => by cases h
  | _ :: Γ, ρ, u, h => by
    cases h with
    | head => exact ρ.1.2.1
    | tail _ h => exact envTerms_idZero Γ ρ.2 u h

theorem envTerms_lc : (Γ : List HolType) → (ρ : EnvD CT Γ) →
    ∀ u, u ∈ envTerms Γ ρ → lcAt 0 u = true
  | [], _, _, h => by cases h
  | _ :: Γ, ρ, u, h => by
    cases h with
    | head => exact ρ.1.2.2.elim fun w => wt_lc w
    | tail _ h => exact envTerms_lc Γ ρ.2 u h

theorem envTerms_length : (Γ : List HolType) → (ρ : EnvD CT Γ) →
    (envTerms Γ ρ).length = Γ.length
  | [], _ => rfl
  | _ :: Γ, ρ => by simp [envTerms, envTerms_length Γ ρ.2]

/-- Substituting an environment of closed terms for the outer context leaves
a term typed in the inner one. -/
theorem msub_wt : {Γ : List HolType} → {t : Term} → {ty : HolType} → Wt Γ t ty →
    ∀ (Γi Γo : List HolType) (ρ : EnvD CT Γo), Γ = Γi ++ Γo →
    Nonempty (Wt Γi (msubAt Γi.length (envTerms Γo ρ) t) ty)
  | _, _, _, .bvar _ i ty id h, Γi, Γo, ρ, hΓ => by
    subst hΓ
    simp only [msubAt]
    by_cases hi : i < Γi.length
    · rw [if_pos hi]
      exact ⟨Wt.bvar Γi i ty id (by rwa [List.getElem?_append_left hi] at h)⟩
    · rw [if_neg hi]
      have h' : Γo[i - Γi.length]? = some ty := by
        rwa [List.getElem?_append_right (Nat.le_of_not_lt hi)] at h
      rw [envTerms_get Γo ρ _ ty h']
      obtain ⟨w⟩ := (gEnvGet Γo ρ _ ty h').2.2
      exact ⟨weakenR Γi w⟩
  | _, _, _, .fvar _ n ty id, Γi, _, _, _ => ⟨Wt.fvar Γi n ty id⟩
  | _, _, _, .const _ n p ty id, Γi, _, _, _ => ⟨Wt.const Γi n p ty id⟩
  | _, _, _, .app _ _ _ dom cod iArr id wf wa, Γi, Γo, ρ, hΓ => by
    obtain ⟨wf'⟩ := msub_wt wf Γi Γo ρ hΓ
    obtain ⟨wa'⟩ := msub_wt wa Γi Γo ρ hΓ
    exact ⟨Wt.app Γi _ _ dom cod iArr id wf' wa'⟩
  | _, _, _, .abs _ _ bty cod iArr id wb, Γi, Γo, ρ, hΓ => by
    obtain ⟨wb'⟩ := msub_wt wb (bty :: Γi) Γo ρ (by rw [hΓ]; rfl)
    exact ⟨Wt.abs Γi _ bty cod iArr id wb'⟩

/-!
## Normal forms
-/

/-- The term the model reads a derivation as, under a substitution `θ` for
the free variables. -/
def nf (θ : (n : OTName) → (ty : HolType) → CT ty) :
    {Γ : List HolType} → {t : Term} → {ty : HolType} → Wt Γ t ty → Term
  | _, _, _, .bvar _ i ty _ _ => .mk 0 (.bvar i ty)
  | _, _, _, .fvar _ n ty _ => (θ n ty).1
  | _, _, _, .const _ n p ty _ => .mk 0 (.const n p ty)
  | _, _, _, .app _ _ _ _ cod iArr _ wf wa =>
    match iArr with
    | 0 => mkAppT (nf θ wf) (nf θ wa) cod
    | _ + 1 => dfltTm cod
  | _, _, _, .abs _ _ bty cod iArr _ wb =>
    match iArr with
    | 0 => mkAbsT bty (nf θ wb) cod
    | i + 1 => dfltTm (arrowAt (i + 1) bty cod)

theorem nf_idZero (θ : (n : OTName) → (ty : HolType) → CT ty) :
    {Γ : List HolType} → {t : Term} → {ty : HolType} → (w : Wt Γ t ty) → IdZero (nf θ w)
  | _, _, _, .bvar _ _ _ _ _ => rfl
  | _, _, _, .fvar _ n ty _ => (θ n ty).2.1
  | _, _, _, .const _ _ _ _ _ => rfl
  | _, _, _, .app _ _ _ _ _ iArr _ wf wa => by
    cases iArr with
    | zero => exact ⟨rfl, nf_idZero θ wf, nf_idZero θ wa⟩
    | succ _ => rfl
  | _, _, _, .abs _ _ _ _ iArr _ wb => by
    cases iArr with
    | zero => exact ⟨rfl, nf_idZero θ wb⟩
    | succ _ => rfl

theorem nf_wt (θ : (n : OTName) → (ty : HolType) → CT ty) :
    {Γ : List HolType} → {t : Term} → {ty : HolType} → (w : Wt Γ t ty) →
    Nonempty (Wt Γ (nf θ w) ty)
  | Γ, _, _, .bvar _ i ty _ h => ⟨Wt.bvar Γ i ty 0 h⟩
  | Γ, _, _, .fvar _ n ty _ => (θ n ty).2.2.elim fun w => ⟨weakenR Γ w⟩
  | Γ, _, _, .const _ n p ty _ => ⟨Wt.const Γ n p ty 0⟩
  | Γ, _, _, .app _ _ _ dom cod iArr _ wf wa => by
    cases iArr with
    | zero =>
      obtain ⟨wf'⟩ := nf_wt θ wf
      obtain ⟨wa'⟩ := nf_wt θ wa
      exact ⟨Wt.app Γ _ _ dom cod 0 0 wf' wa'⟩
    | succ _ => exact ⟨Wt.fvar Γ _ _ 0⟩
  | Γ, _, _, .abs _ _ bty cod iArr _ wb => by
    cases iArr with
    | zero =>
      obtain ⟨wb'⟩ := nf_wt θ wb
      exact ⟨Wt.abs Γ _ bty cod 0 0 wb'⟩
    | succ _ => exact ⟨Wt.fvar Γ _ _ 0⟩

/-!
## The truth lemma
-/

section Truth

variable {axs : List (List Term × Term)} {M : Term → Prop} {N : Nat}
  (hcon : Consistent axs M)
  (hmax : ∀ t, Consistent axs (fun y => M y ∨ y = t) → M t)
  (hW : ∀ k : WKey, k.Valid → M (wAx N k))

/-- The classes of an environment of closed terms. -/
def classEnv (M : Term → Prop) : (Γ : List HolType) → EnvD CT Γ → EnvD (TD M) Γ
  | [], _ => ()
  | _ :: Γ, ρ => (tcl M ρ.1, classEnv M Γ ρ.2)

theorem classEnv_get (M : Term → Prop) : (Γ : List HolType) → (ρ : EnvD CT Γ) → (i : Nat) →
    (ty : HolType) → (h : Γ[i]? = some ty) →
    gEnvGet Γ (classEnv M Γ ρ) i ty h = tcl M (gEnvGet Γ ρ i ty h)
  | [], _, _, _, h => by simp at h
  | a :: Γ, ρ, 0, ty, h => by
    have hty : a = ty := by simpa using h
    subst hty
    rfl
  | _ :: Γ, ρ, i + 1, ty, h => classEnv_get M Γ ρ.2 i ty (List.getElem?_cons_succ ▸ h)

theorem exists_repEnv (M : Term → Prop) : (Γ : List HolType) → (ρ : EnvD (TD M) Γ) →
    ∃ r : EnvD CT Γ, classEnv M Γ r = ρ
  | [], _ => ⟨(), rfl⟩
  | _ :: Γ, ρ => by
    obtain ⟨x, hx⟩ := Quot.exists_rep ρ.1
    obtain ⟨r, hr⟩ := exists_repEnv M Γ ρ.2
    exact ⟨(x, r), by
      show (tcl M x, classEnv M Γ r) = ρ
      rw [hr]
      exact Prod.ext hx rfl⟩

theorem tLam_pos {M : Term → Prop} {a b : HolType} {F : TD M a → TD M b}
    (h : RepBody M a b F) :
    tLam M 0 a b F =
      tcl M (absCT a b (Classical.choose h) (Classical.choose (Classical.choose_spec h))
        (Classical.choose (Classical.choose_spec (Classical.choose_spec h)))) :=
  dif_pos h

include hcon hmax hW in
/-- Two bodies that represent one function have abstractions that `M` holds
equal. This is the witness axiom at work. -/
theorem abs_unique {a b : HolType} {b₁ b₂ : Term} (hz₁ : IdZero b₁) (hz₂ : IdZero b₂)
    (w₁ : Nonempty (Wt [a] b₁ b)) (w₂ : Nonempty (Wt [a] b₂ b))
    (h : ∀ x : CT a, tcl M (substCT b₁ hz₁ w₁ x) = tcl M (substCT b₂ hz₂ w₂ x)) :
    tcl M (absCT a b b₁ hz₁ w₁) = tcl M (absCT a b b₂ hz₂ w₂) := by
  let k : WKey := ⟨a, b, b₁, b₂⟩
  have hk : k.Valid := ⟨w₁, w₂, hz₁, hz₂⟩
  refine Quot.sound (witnessed_xi hcon hmax hW hk ?_)
  have hc := (tcl_eq_iff hcon hmax _ _).mp (h (fvarCT (wName N k) a))
  obtain ⟨w₁'⟩ := w₁
  obtain ⟨w₂'⟩ := w₂
  have wc : Wt [] (wVar N k) a := Wt.fvar [] _ _ 0
  have hβ₁ : Proves axs M (semEqTerm (mkAppT k.f (wVar N k) b)
      (termSubst 0 (wVar N k) b₁) b) :=
    ⟨[], fun _ h => (by cases h), Deriv.beta a b₁ b _ ⟨w₁'⟩ ⟨wc⟩⟩
  have hβ₂ : Proves axs M (semEqTerm (mkAppT k.g (wVar N k) b)
      (termSubst 0 (wVar N k) b₂) b) :=
    ⟨[], fun _ h => (by cases h), Deriv.beta a b₂ b _ ⟨w₂'⟩ ⟨wc⟩⟩
  have hmid : Proves axs M (semEqTerm (termSubst 0 (wVar N k) b₁)
      (termSubst 0 (wVar N k) b₂) b) :=
    proves_assume (ct_eq_isBool (substCT b₁ hz₁ ⟨w₁'⟩ (fvarCT (wName N k) a))
      (substCT b₂ hz₂ ⟨w₂'⟩ (fvarCT (wName N k) a))) hc
  exact m_of_proves hcon hmax (proves_trans (proves_trans hβ₁ hmid) (proves_sym hβ₂))

include hcon hmax hW in
/-- Under a valuation by classes of closed terms, a term denotes the class of
its normal form with representatives substituted. -/
theorem truth_lemma (θ : (n : OTName) → (ty : HolType) → CT ty) :
    {Γ : List HolType} → {t : Term} → {ty : HolType} → (w : Wt Γ t ty) →
    (ρ : EnvD CT Γ) →
    ∃ c : CT ty, c.1 = msubAt 0 (envTerms Γ ρ) (nf θ w) ∧
      den ((termFrame hcon hmax).setFvar fun n ty => tcl M (θ n ty)) (classEnv M Γ ρ) w =
        tcl M c
  | Γ, _, _, .bvar _ i ty _ h, ρ => by
    refine ⟨gEnvGet Γ ρ i ty h, ?_, classEnv_get M Γ ρ i ty h⟩
    simp [nf, msubAt, envTerms_get Γ ρ i ty h]
  | Γ, _, _, .fvar _ n ty _, ρ => by
    refine ⟨θ n ty, ?_, rfl⟩
    exact ((θ n ty).2.2.elim fun w =>
      msub_closed _ _ 0 (wt_lc w)).symm
  | Γ, _, _, .const _ n p ty _, ρ => ⟨constCT n p ty, rfl, rfl⟩
  | Γ, _, _, .app _ _ _ dom cod iArr _ wf wa, ρ => by
    cases iArr with
    | succ i => exact ⟨dfltCT cod, rfl, rfl⟩
    | zero =>
      obtain ⟨cf, hcf, hf⟩ := truth_lemma θ wf ρ
      obtain ⟨ca, hca, ha⟩ := truth_lemma θ wa ρ
      refine ⟨appCT cf ca, ?_, ?_⟩
      · show mkAppT cf.1 ca.1 cod = _
        rw [hcf, hca]
        rfl
      · exact congr (congrArg (tApp hcon hmax 0 dom cod) hf) ha
  | Γ, _, _, .abs _ _ bty cod iArr _ wb, ρ => by
    cases iArr with
    | succ i => exact ⟨dfltCT _, rfl, rfl⟩
    | zero =>
      obtain ⟨wb'⟩ := nf_wt θ wb
      have hlc : lcAt (0 + 1 + (envTerms Γ ρ).length) (nf θ wb) = true := by
        have := wt_lc wb'
        rw [envTerms_length]
        simpa [Nat.add_comm] using this
      have hzb : IdZero (msubAt 1 (envTerms Γ ρ) (nf θ wb)) :=
        idZero_msub _ (envTerms_idZero Γ ρ) _ 1 (nf_idZero θ wb)
      have hwb : Nonempty (Wt [bty] (msubAt 1 (envTerms Γ ρ) (nf θ wb)) cod) :=
        msub_wt wb' [bty] Γ ρ rfl
      have hrep : ∀ x : CT bty,
          den ((termFrame hcon hmax).setFvar fun n ty => tcl M (θ n ty))
              (gEnvWith (D := TD M) bty (tcl M x) (classEnv M Γ ρ)) wb =
            tcl M (substCT _ hzb hwb x) := by
        intro x
        obtain ⟨c, hc, hd⟩ := truth_lemma θ wb (gEnvWith (D := CT) bty x ρ)
        have hd' : den ((termFrame hcon hmax).setFvar fun n ty => tcl M (θ n ty))
            (gEnvWith (D := TD M) bty (tcl M x) (classEnv M Γ ρ)) wb = tcl M c := hd
        rw [hd']
        congr 1
        apply Subtype.ext
        rw [hc]
        exact msub_cons x.1 _ (envTerms_lc Γ ρ) _ 0 hlc
      have hR : RepBody M bty cod (fun v =>
          den ((termFrame hcon hmax).setFvar fun n ty => tcl M (θ n ty))
            (gEnvWith (D := TD M) bty v (classEnv M Γ ρ)) wb) := ⟨_, hzb, hwb, hrep⟩
      refine ⟨absCT bty cod _ hzb hwb, rfl, ?_⟩
      refine Eq.trans (tLam_pos hR) ?_
      refine abs_unique hcon hmax hW _ _ _ _ ?_
      intro x
      exact (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hR)) x).symm.trans
        (hrep x)

end Truth

end PanZk.HolMeta
