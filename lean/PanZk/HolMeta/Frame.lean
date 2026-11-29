import PanZk.HolMeta.Deriv

/-!
General models.

A frame gives every type a carrier, with an application map and an
abstraction map between a carrier of functions and the functions it stands
for. Abstraction is total, and `Rep` says which functions it represents
faithfully: `app (lam f) = f` is required only for those. A frame is closed
under comprehension when every function a term defines is representable,
and then it validates `betaConv`. Application need not be injective on
functions, so eta can fail.

A standard model is the frame whose function carriers are all functions.
-/

namespace PanZk.HolMeta

open PanZk.OpenTheory

/-!
## Environments over an arbitrary carrier
-/

def EnvD (D : HolType → Type) : List HolType → Type
  | [] => Unit
  | t :: rest => D t × EnvD D rest

def gEnvAppend {D : HolType → Type} : {A B : List HolType} → EnvD D A → EnvD D B → EnvD D (A ++ B)
  | [], _, (), e => e
  | _ :: _, _, (v, rest), e => (v, gEnvAppend rest e)

def gEnvGet {D : HolType → Type} :
    (Γ : List HolType) → EnvD D Γ → (i : Nat) → (ty : HolType) →
      Γ[i]? = some ty → D ty
  | [], _, _, _, h => by simp at h
  | _ :: _, ρ, 0, _, h => by
      simp at h
      subst h
      exact ρ.1
  | _ :: Γ, ρ, i + 1, ty, h =>
      gEnvGet Γ ρ.2 i ty (List.getElem?_cons_succ ▸ h)

def gEnvWith {D : HolType → Type} (bty : HolType) {Γ : List HolType}
    (v : D bty) (ρ : EnvD D Γ) : EnvD D (bty :: Γ) :=
  (v, ρ)

theorem gEnvAppend_nil {D : HolType → Type} {Γ : List HolType} (e : EnvD D Γ) :
    @gEnvAppend D [] Γ () e = e := rfl

theorem gEnvAppend_cons {D : HolType → Type} {t : HolType} {Γ Δ : List HolType}
    (v : D t) (ρ : EnvD D Γ) (e : EnvD D Δ) :
    gEnvAppend (gEnvWith t v ρ) e = gEnvWith t v (gEnvAppend ρ e) := rfl

theorem gEnvGet_append_left {D : HolType → Type} :
    (pre Γ : List HolType) → (ρpre : EnvD D pre) → (ρΓ : EnvD D Γ) →
    (i : Nat) → (ty : HolType) → (hi : i < pre.length) →
    (h : (pre ++ Γ)[i]? = some ty) →
    gEnvGet (pre ++ Γ) (gEnvAppend ρpre ρΓ) i ty h =
      gEnvGet pre ρpre i ty (by
        rw [List.getElem?_append_left hi] at h
        exact h)
  | [], _, _, _, _, _, hi, _ => by simp at hi
  | _ :: _, _, _, _, 0, _, _, h => by
      simp at h
      subst h
      rfl
  | _ :: tl, Γ, ρpre, ρΓ, i + 1, ty, hi, h =>
      gEnvGet_append_left tl Γ ρpre.2 ρΓ i ty
        (by simp at hi; exact hi)
        (by simp at h; exact h)

theorem gEnvGet_proof_irrel {D : HolType → Type} {Γ : List HolType} (ρ : EnvD D Γ) {i ty}
    (h1 h2 : Γ[i]? = some ty) : gEnvGet Γ ρ i ty h1 = gEnvGet Γ ρ i ty h2 := by
  have h := proof_irrel h1 h2
  subst h
  rfl

theorem gEnvGet_skip_mid {D : HolType → Type} (pre Δ Γ : List HolType)
    (ρpre : EnvD D pre) (ρΔ : EnvD D Δ) (ρΓ : EnvD D Γ)
    (i : Nat) (ty : HolType) (hi : i < pre.length)
    (h1 : (pre ++ (Δ ++ Γ))[i]? = some ty) (h2 : (pre ++ Γ)[i]? = some ty) :
    gEnvGet (pre ++ (Δ ++ Γ)) (gEnvAppend ρpre (gEnvAppend ρΔ ρΓ)) i ty h1 =
      gEnvGet (pre ++ Γ) (gEnvAppend ρpre ρΓ) i ty h2 := by
  have hL := gEnvGet_append_left pre (Δ ++ Γ) ρpre (gEnvAppend ρΔ ρΓ) i ty hi h1
  have hR := gEnvGet_append_left pre Γ ρpre ρΓ i ty hi h2
  exact hL.trans ((gEnvGet_proof_irrel ρpre _ _).trans hR.symm)

theorem gEnvGet_at_length {D : HolType → Type} :
    (Γi Γo : List HolType) → (targ : HolType) → (ρi : EnvD D Γi) →
    (v : D targ) → (ρo : EnvD D Γo) →
    (h : (Γi ++ targ :: Γo)[Γi.length]? = some targ) →
    gEnvGet (Γi ++ targ :: Γo) (gEnvAppend ρi (gEnvWith targ v ρo)) Γi.length targ h = v
  | [], _, _, (), v, _, _ => rfl
  | hd :: tl, Γo, targ, ρi, v, ρo, h =>
      gEnvGet_at_length tl Γo targ ρi.2 v ρo (by
        have hcons : ((hd :: tl) ++ targ :: Γo) = hd :: (tl ++ targ :: Γo) := rfl
        rw [hcons, List.length_cons, List.getElem?_cons_succ] at h
        exact h)

theorem gEnvGet_idx {D : HolType → Type} {Γ : List HolType} (ρ : EnvD D Γ) {i j : Nat} {ty : HolType}
    (hij : i = j) (h : Γ[i]? = some ty) :
    gEnvGet Γ ρ i ty h = gEnvGet Γ ρ j ty (hij ▸ h) := by
  cases hij
  rfl

theorem gEnvGet_peel {D : HolType → Type} {a : HolType} {Γ : List HolType}
    (v : D a) (ρ : EnvD D Γ) (i : Nat) (ty : HolType)
    (h : (a :: Γ)[i + 1]? = some ty) :
    gEnvGet (a :: Γ) (v, ρ) (i + 1) ty h =
      gEnvGet Γ ρ i ty (List.getElem?_cons_succ ▸ h) :=
  gEnvGet_proof_irrel ρ (by simp at h; exact h) (List.getElem?_cons_succ ▸ h)

theorem gEnvGet_shift {D : HolType → Type} :
    (pre rest : List HolType) → (a : HolType) → (ρpre : EnvD D pre) →
    (v : D a) → (ρrest : EnvD D rest) →
    (k : Nat) → (ty : HolType) →
    (h : (pre ++ a :: rest)[idxAfter pre (k + 1)]? = some ty) →
    gEnvGet (pre ++ a :: rest) (gEnvAppend ρpre (gEnvWith a v ρrest))
        (idxAfter pre (k + 1)) ty h =
      gEnvGet (pre ++ rest) (gEnvAppend ρpre ρrest) (idxAfter pre k) ty
        (shiftLookup pre rest a k h)
  | [], _, _, (), _, ρrest, _, _, h =>
      gEnvGet_proof_irrel ρrest (by simp at h; exact h) h
  | _ :: tl, rest, a, (ρhd, ρtl), v, ρrest, k, ty, h => by
      have ih := gEnvGet_shift tl rest a ρtl v ρrest k ty h
      exact (gEnvGet_peel ρhd (gEnvAppend ρtl (gEnvWith a v ρrest))
          (idxAfter tl (k + 1)) ty h).trans
        ((gEnvGet_proof_irrel _ _ _).trans (ih.trans
          ((gEnvGet_proof_irrel _ _ _).trans
            (gEnvGet_peel ρhd (gEnvAppend ρtl ρrest) (idxAfter tl k) ty
              (shiftLookup tl rest a k h)).symm)))

/-!
## Frames
-/

structure Frame where
  D : HolType → Type
  app : (i : Nat) → (a b : HolType) → D (arrowAt i a b) → D a → D b
  lam : (i : Nat) → (a b : HolType) → (D a → D b) → D (arrowAt i a b)
  /-- The functions `lam` represents faithfully. -/
  Rep : (i : Nat) → (a b : HolType) → (D a → D b) → Prop
  beta : ∀ i a b f, Rep i a b f → app i a b (lam i a b f) = f
  truth : (i : Nat) → D (boolAt i) → Prop
  /-- Booleans with the same truth value are equal. -/
  boolExt : ∀ i (p q : D (boolAt i)), (truth i p ↔ truth i q) → p = q
  const : (n : OTName) → (p : CProv) → (ty : HolType) → D ty
  fvar : (n : OTName) → (ty : HolType) → D ty
  /-- Primitive equality at an equality type is equality of the carrier. -/
  eqStd : ∀ (α : HolType) (i j k : Nat) (x y : D α),
    truth k (app j α (boolAt k)
      (app i α (arrowAt j α (boolAt k))
        (const eqName .undef (arrowAt i α (arrowAt j α (boolAt k)))) x) y) ↔ x = y

def den (F : Frame) :
    {Γ : List HolType} → EnvD F.D Γ → {t : Term} → {ty : HolType} → Wt Γ t ty → F.D ty
  | _, ρ, _, _, .bvar _ i ty _ h => gEnvGet _ ρ i ty h
  | _, _, _, _, .fvar _ name ty _ => F.fvar name ty
  | _, _, _, _, .const _ name prov ty _ => F.const name prov ty
  | _, ρ, _, _, .app _ _ _ dom cod iArr _ wf wa => F.app iArr dom cod (den F ρ wf) (den F ρ wa)
  | _, ρ, _, _, .abs _ _ bty cod iArr _ wb =>
    F.lam iArr bty cod fun v => den F (gEnvWith bty v ρ) wb

/-- Closed under comprehension: the function every abstraction defines is
representable. -/
def Frame.Comp (F : Frame) : Prop :=
  ∀ (Γ : List HolType) (body : Term) (bty cod : HolType) (iArr : Nat)
    (wb : Wt (bty :: Γ) body cod) (ρ : EnvD F.D Γ),
    F.Rep iArr bty cod fun v => den F (gEnvWith bty v ρ) wb

theorem den_termCast (F : Frame) {Γ t t' ty}
    (h : t = t') (w : Wt Γ t ty) (ρ : EnvD F.D Γ) :
    den F ρ (termCast h w) = den F ρ w := by
  subst h
  rfl

theorem den_wtCast (F : Frame) {Γ t ty ty'}
    (h : ty = ty') (w : Wt Γ t ty) (ρ : EnvD F.D Γ) :
    den F ρ (wtCast h w) = cast (congrArg F.D h) (den F ρ w) := by
  subst h
  rfl

/-- An equation is true exactly when its sides have one value. -/
theorem den_semEq (F : Frame) {Γ l r α}
    (wl : Wt Γ l α) (wr : Wt Γ r α) (ρ : EnvD F.D Γ) :
    F.truth 0 (den F ρ (wtSemEq wl wr)) ↔ den F ρ wl = den F ρ wr := by
  simp only [wtSemEq, wtEqConst, den]
  exact F.eqStd α 0 0 0 _ _

theorem den_unique (F : Frame) : {Γ : List HolType} → {t : Term} → {ty : HolType} →
    (w₁ w₂ : Wt Γ t ty) → (ρ : EnvD F.D Γ) → den F ρ w₁ = den F ρ w₂
  | _, _, _, .bvar _ _ _ _ _, w₂, ρ => by
    cases w₂
    exact gEnvGet_proof_irrel ρ _ _
  | _, _, _, .fvar _ _ _ _, w₂, _ => by cases w₂; rfl
  | _, _, _, .const _ _ _ _ _, w₂, _ => by cases w₂; rfl
  | _, _, _, .app _ _ _ dom cod iArr _ wf wa, w₂, ρ => by
    cases w₂ with
    | app _ _ _ dom' _ iArr' _ wf' wa' =>
      obtain ⟨hi, hd, _⟩ := arrowAt_inj (wt_unique wf wf')
      subst hi hd
      simp only [den]
      rw [den_unique F wf wf' ρ, den_unique F wa wa' ρ]
  | _, _, _, .abs _ _ bty _ _ _ wb, w₂, ρ => by
    cases w₂ with
    | abs _ _ _ _ _ _ wb' =>
      simp only [den]
      exact congrArg _ (funext fun v => den_unique F wb wb' (gEnvWith bty v ρ))

theorem den_weakenUnder (F : Frame) :
    (pre Δ Γ : List HolType) → {t : Term} → {ty : HolType} →
    (w : Wt (pre ++ Γ) t ty) → (h : lcAt pre.length t = true) →
    (ρpre : EnvD F.D pre) → (ρΔ : EnvD F.D Δ) → (ρΓ : EnvD F.D Γ) →
    den F (gEnvAppend ρpre (gEnvAppend ρΔ ρΓ)) (weakenUnder pre Δ w h) =
      den F (gEnvAppend ρpre ρΓ) w
  | _, _, _, _, _, .fvar _ _ _ _, _, _, _, _ => by
      simp [weakenUnder, den]
  | _, _, _, _, _, .const _ _ _ _ _, _, _, _, _ => by
      simp [weakenUnder, den]
  | pre, Δ, Γ, _, _, .bvar _ i ty _ hget, h, ρpre, ρΔ, ρΓ => by
      simp only [weakenUnder, den]
      exact gEnvGet_skip_mid pre Δ Γ ρpre ρΔ ρΓ i ty (lc_bvar h)
        (get_prefix_skip (lc_bvar h) hget) hget
  | pre, Δ, Γ, _, _, .app _ _ _ _ _ _ _ wf wa, h, ρpre, ρΔ, ρΓ => by
      simp only [weakenUnder, den]
      rw [den_weakenUnder F pre Δ Γ wf (lc_app_left h) ρpre ρΔ ρΓ,
          den_weakenUnder F pre Δ Γ wa (lc_app_right h) ρpre ρΔ ρΓ]
  | pre, Δ, Γ, _, _, .abs _ _ bty _ _ _ wb, h, ρpre, ρΔ, ρΓ => by
      simp only [weakenUnder, den]
      exact congrArg _ (funext fun v =>
        den_weakenUnder F (bty :: pre) Δ Γ wb (lc_abs_body h) (gEnvWith bty v ρpre) ρΔ ρΓ)
termination_by pre Δ Γ t ty w _ _ _ _ => sizeOf w

/-- `⟦t[u/x]⟧ρ = ⟦t⟧(ρ[x ↦ ⟦u⟧ρ])` for a locally closed `u`. -/
theorem den_subst (F : Frame) {Γo : List HolType} {arg : Term} {targ : HolType}
    (warg : Wt Γo arg targ) (hlc : lcAt 0 arg = true) :
    {Γi : List HolType} → {t : Term} → {ty : HolType} →
    (w : Wt (Γi ++ targ :: Γo) t ty) →
    (ρi : EnvD F.D Γi) → (ρo : EnvD F.D Γo) →
    den F (gEnvAppend ρi ρo) (substWt warg hlc w) =
      den F (gEnvAppend ρi (gEnvWith targ (den F ρo warg) ρo)) w
  | _, _, _, .fvar _ _ _ _, _, _ => by simp [substWt, den]
  | _, _, _, .const _ _ _ _ _, _, _ => by simp [substWt, den]
  | _, _, _, .app _ _ _ _ _ _ _ wf wa, ρi, ρo => by
      simp only [substWt, den]
      rw [den_subst F warg hlc wf ρi ρo, den_subst F warg hlc wa ρi ρo]
  | Γi, _, _, .abs _ _ bty _ _ _ wb, ρi, ρo => by
      simp only [substWt, den]
      exact congrArg _ (funext fun v =>
        den_subst F warg hlc (Γi := bty :: Γi) wb (gEnvWith bty v ρi) ρo)
  | Γi, _, ty, .bvar _ i _ _ hget, ρi, ρo => by
      simp only [substWt, den]
      split
      · rename_i hlt
        rw [den_termCast]
        exact (gEnvGet_skip_mid Γi [targ] Γo ρi
          (gEnvWith targ (den F ρo warg) ()) ρo i ty hlt hget
          (get_drop_mid hlt hget)).symm
      · rename_i hlt
        split
        · rename_i heq
          rw [den_termCast, den_wtCast]
          have hty := get_length_eq Γi targ Γo heq hget
          have hweak := den_weakenUnder F [] Γi Γo warg hlc () ρi ρo
          simp only [gEnvAppend_nil] at hweak
          subst hty
          subst heq
          simpa using hweak.trans
            (gEnvGet_at_length Γi Γo ty ρi (den F ρo warg) ρo (get_length_self Γi ty Γo)).symm
        · rename_i heq
          rw [den_termCast]
          simp only [den]
          have hgt : Γi.length < i := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm heq)
          have hk : i = Nat.succ (Γi.length + (i - Γi.length - 1)) := by omega
          generalize kdef : i - Γi.length - 1 = k at hk
          subst hk
          have hbig : idxAfter Γi (k + 1) = Nat.succ (Γi.length + k) := by
            rw [idxAfter_eq]
            omega
          have hsmall : idxAfter Γi k = Γi.length + k := idxAfter_eq Γi k
          have hget' : (Γi ++ targ :: Γo)[idxAfter Γi (k + 1)]? = some ty :=
            hbig.symm ▸ hget
          have hsh := gEnvGet_shift Γi Γo targ ρi (den F ρo warg) ρo k ty hget'
          have hr := gEnvGet_idx
            (gEnvAppend ρi (gEnvWith targ (den F ρo warg) ρo)) hbig.symm hget
          have hl := gEnvGet_idx (gEnvAppend ρi ρo) hsmall.symm
            (get_shift_down Γi targ Γo hgt hget)
          exact hl.trans ((gEnvGet_proof_irrel _ _ _).trans
            (hsh.symm.trans ((gEnvGet_proof_irrel _ _ _).trans hr.symm)))

/-- `betaConv` in a frame closed under comprehension. -/
theorem den_beta (F : Frame) (hF : F.Comp) {Γ : List HolType} {body arg : Term}
    {bty cod : HolType} {iArr idAbs idApp : Nat}
    (wb : Wt (bty :: Γ) body cod) (wa : Wt Γ arg bty)
    (hlc : lcAt 0 arg = true) (ρ : EnvD F.D Γ) :
    den F ρ (Wt.app Γ (Term.mk idAbs (.abs bty body (arrowAt iArr bty cod))) arg
        bty cod iArr idApp (Wt.abs Γ body bty cod iArr idAbs wb) wa) =
      den F ρ (substWt wa hlc (Γi := []) wb) := by
  simp only [den]
  rw [F.beta iArr bty cod _ (hF Γ body bty cod iArr wb ρ)]
  have hsub := den_subst F wa hlc (Γi := []) wb () ρ
  simp only [gEnvAppend_nil] at hsub
  exact hsub.symm

/-!
## Revaluing, reindexing, and the remaining substitution lemmas
-/

def Frame.setFvar (F : Frame) (φ : (n : OTName) → (ty : HolType) → F.D ty) : Frame where
  D := F.D
  app := F.app
  lam := F.lam
  Rep := F.Rep
  beta := F.beta
  truth := F.truth
  boolExt := F.boolExt
  const := F.const
  fvar := φ
  eqStd := F.eqStd

/-- The frame that reads a type through `σ`. -/
def Frame.reindex (F : Frame) (σ : String → HolType) : Frame where
  D := fun ty => F.D (tySubst σ ty)
  app := fun i a b => F.app i (tySubst σ a) (tySubst σ b)
  lam := fun i a b => F.lam i (tySubst σ a) (tySubst σ b)
  Rep := fun i a b => F.Rep i (tySubst σ a) (tySubst σ b)
  beta := fun i a b => F.beta i (tySubst σ a) (tySubst σ b)
  truth := F.truth
  boolExt := F.boolExt
  const := fun n p ty => F.const n p (tySubst σ ty)
  fvar := fun n ty => F.fvar n (tySubst σ ty)
  eqStd := fun α i j k => F.eqStd (tySubst σ α) i j k

theorem den_weakenR (F : Frame) (Δ : List HolType) :
    {Γ : List HolType} → {t : Term} → {ty : HolType} → (w : Wt Γ t ty) →
    (ρ : EnvD F.D Γ) → (δ : EnvD F.D Δ) →
    den F (gEnvAppend ρ δ) (weakenR Δ w) = den F ρ w
  | Γ, _, _, .bvar _ i ty _ h, ρ, δ => by
    simp only [weakenR, den]
    exact (gEnvGet_append_left Γ Δ ρ δ i ty (List.getElem?_eq_some_iff.mp h).1 _).trans
      (gEnvGet_proof_irrel ρ _ _)
  | _, _, _, .fvar _ _ _ _, _, _ => rfl
  | _, _, _, .const _ _ _ _ _, _, _ => rfl
  | _, _, _, .app _ _ _ _ _ _ _ wf wa, ρ, δ => by
    simp only [weakenR, den]
    rw [den_weakenR F Δ wf ρ δ, den_weakenR F Δ wa ρ δ]
  | _, _, _, .abs _ _ bty _ _ _ wb, ρ, δ => by
    simp only [weakenR, den]
    exact congrArg _ (funext fun v => den_weakenR F Δ wb (gEnvWith bty v ρ) δ)

/-- The value of each variable after the substitution `θ`. -/
def gFvVal (F : Frame) (θ : FvMap) (n : OTName) (ty : HolType) : F.D ty :=
  match θ n ty with
  | some p => den F (Γ := []) () p.2
  | none => F.fvar n ty

theorem den_fvSubst (F : Frame) (θ : FvMap) :
    {Γ : List HolType} → {t : Term} → {ty : HolType} → (w : Wt Γ t ty) →
    (ρ : EnvD F.D Γ) →
    den F ρ (fvSubstWt θ w) = den (F.setFvar (gFvVal F θ)) ρ w
  | Γ, _, _, .fvar _ n ty _, ρ => by
    simp only [fvSubstWt]
    split
    · rename_i p h
      rw [den_termCast]
      have hw := den_weakenR F Γ p.2 () ρ
      simp only [gEnvAppend_nil] at hw
      simp only [den, Frame.setFvar, gFvVal, h]
      exact hw
    · rename_i h
      rw [den_termCast]
      simp only [den, Frame.setFvar, gFvVal, h]
  | _, _, _, .bvar _ _ _ _ _, _ => rfl
  | _, _, _, .const _ _ _ _ _, _ => rfl
  | _, _, _, .app _ _ _ _ _ _ _ wf wa, ρ => by
    simp only [fvSubstWt, den]
    rw [den_fvSubst F θ wf ρ, den_fvSubst F θ wa ρ]
    rfl
  | _, _, _, .abs _ _ bty _ _ _ wb, ρ => by
    simp only [fvSubstWt, den]
    exact congrArg _ (funext fun v => den_fvSubst F θ wb (gEnvWith bty v ρ))

open Classical in
/-- The valuation with `name : ty` set to `x`. -/
noncomputable def gFvUpdate {D : HolType → Type}
    (φ : (n : OTName) → (ty : HolType) → D ty)
    (name : OTName) (ty : HolType) (x : D ty) : (n : OTName) → (ty' : HolType) → D ty' :=
  fun n ty' => if h : n = name ∧ ty' = ty then cast (congrArg D h.2.symm) x else φ n ty'

open Classical in
theorem den_close (F : Frame) (name : OTName) (ty : HolType) (x : F.D ty) :
    {Γ : List HolType} → {t : Term} → {τ : HolType} → (w : Wt Γ t τ) →
    (ρ : EnvD F.D Γ) →
    den F (gEnvAppend ρ (gEnvWith ty (Γ := []) x ())) (closeWt name ty w) =
      den (F.setFvar (gFvUpdate F.fvar name ty x)) ρ w
  | Γ, _, _, .fvar _ n tty _, ρ => by
    simp only [closeWt]
    split
    · rename_i h
      rw [den_termCast, den_wtCast]
      simp only [den, Frame.setFvar, gFvUpdate, dite_eq_left h]
      rw [gEnvGet_at_length Γ [] ty ρ x ()]
    · rename_i h
      rw [den_termCast]
      simp only [den, Frame.setFvar, gFvUpdate, dite_eq_right h]
  | Γ, _, _, .bvar _ i τ _ h, ρ => by
    simp only [closeWt, den]
    exact (gEnvGet_append_left Γ [ty] ρ (gEnvWith ty (Γ := []) x ()) i τ
      (List.getElem?_eq_some_iff.mp h).1 _).trans (gEnvGet_proof_irrel ρ _ _)
  | _, _, _, .const _ _ _ _ _, _ => rfl
  | _, _, _, .app _ _ _ _ _ _ _ wf wa, ρ => by
    simp only [closeWt, den]
    rw [den_close F name ty x wf ρ, den_close F name ty x wa ρ]
    rfl
  | _, _, _, .abs _ _ bty _ _ _ wb, ρ => by
    simp only [closeWt, den]
    exact congrArg _ (funext fun v => den_close F name ty x wb (gEnvWith bty v ρ))

open Classical in
theorem den_fvFree (F : Frame) (name : OTName) (ty : HolType) (x : F.D ty) :
    {Γ : List HolType} → {t : Term} → {τ : HolType} → (w : Wt Γ t τ) →
    fvFree name ty t → (ρ : EnvD F.D Γ) →
    den (F.setFvar (gFvUpdate F.fvar name ty x)) ρ w = den F ρ w
  | _, _, _, .bvar _ _ _ _ _, _, _ => rfl
  | _, _, _, .fvar _ _ _ _, hf, _ => by
    simp only [fvFree, leafAll] at hf
    simp only [den, Frame.setFvar, gFvUpdate, dite_eq_right hf]
  | _, _, _, .const _ _ _ _ _, _, _ => rfl
  | _, _, _, .app _ _ _ _ _ _ _ wf wa, hf, ρ => by
    simp only [den]
    rw [den_fvFree F name ty x wf hf.1 ρ, den_fvFree F name ty x wa hf.2 ρ]
    rfl
  | _, _, _, .abs _ _ bty _ _ _ wb, hf, ρ => by
    simp only [den]
    exact congrArg _ (funext fun v => den_fvFree F name ty x wb hf.2 (gEnvWith bty v ρ))

/-- Type instantiation of a derivation, with no casts: substitution computes
on arrows. -/
def instWtR (σ : String → HolType) :
    {Γ : List HolType} → {t : Term} → {ty : HolType} → Wt Γ t ty →
      Wt (Γ.map (tySubst σ)) (tmTySubst σ t) (tySubst σ ty)
  | _, _, _, .bvar _ i _ id h =>
    .bvar _ i _ id (by rw [List.getElem?_map, h]; rfl)
  | _, _, _, .fvar _ n _ id => .fvar _ n _ id
  | _, _, _, .const _ n p _ id => .const _ n p _ id
  | _, _, _, .app _ _ _ dom cod iArr id wf wa =>
    .app _ _ _ (tySubst σ dom) (tySubst σ cod) iArr id (instWtR σ wf) (instWtR σ wa)
  | _, _, _, .abs _ _ bty cod iArr id wb =>
    .abs _ _ (tySubst σ bty) (tySubst σ cod) iArr id (instWtR σ wb)

def gEnvInst {D : HolType → Type} (σ : String → HolType) :
    (Γ : List HolType) → EnvD (fun ty => D (tySubst σ ty)) Γ → EnvD D (Γ.map (tySubst σ))
  | [], _ => ()
  | _ :: Γ, ρ => (ρ.1, gEnvInst σ Γ ρ.2)

theorem gEnvGet_inst {D : HolType → Type} (σ : String → HolType) :
    (Γ : List HolType) → (ρ : EnvD (fun ty => D (tySubst σ ty)) Γ) →
    (i : Nat) → (ty : HolType) → (h : Γ[i]? = some ty) →
    (h' : (Γ.map (tySubst σ))[i]? = some (tySubst σ ty)) →
    gEnvGet (Γ.map (tySubst σ)) (gEnvInst σ Γ ρ) i (tySubst σ ty) h' =
      gEnvGet (D := fun ty => D (tySubst σ ty)) Γ ρ i ty h
  | [], _, _, _, h, _ => by simp at h
  | a :: Γ, ρ, 0, ty, h, h' => by
    have hty : a = ty := by simpa using h
    subst hty
    rfl
  | _ :: Γ, ρ, i + 1, ty, h, h' =>
    gEnvGet_inst σ Γ ρ.2 i ty (List.getElem?_cons_succ ▸ h) (List.getElem?_cons_succ ▸ h')

/-- `⟦t[σ]⟧` in `F` is `⟦t⟧` in `F` reindexed by `σ`. -/
theorem den_inst (F : Frame) (σ : String → HolType) :
    {Γ : List HolType} → {t : Term} → {ty : HolType} → (w : Wt Γ t ty) →
    (ρ : EnvD (F.reindex σ).D Γ) →
    den F (gEnvInst σ Γ ρ) (instWtR σ w) = den (F.reindex σ) ρ w
  | Γ, _, _, .bvar _ i ty _ h, ρ => gEnvGet_inst σ Γ ρ i ty h _
  | _, _, _, .fvar _ _ _ _, _ => rfl
  | _, _, _, .const _ _ _ _ _, _ => rfl
  | _, _, _, .app _ _ _ _ _ _ _ wf wa, ρ => by
    simp only [instWtR, den]
    exact congr (congrArg (F.app _ _ _) (den_inst F σ wf ρ)) (den_inst F σ wa ρ)
  | Γ, _, _, .abs _ _ bty _ _ _ wb, ρ => by
    simp only [instWtR, den]
    exact congrArg _ (funext fun v =>
      den_inst F σ wb (gEnvWith (D := (F.reindex σ).D) bty v ρ))

end PanZk.HolMeta
