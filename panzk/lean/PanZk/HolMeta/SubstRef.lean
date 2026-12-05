import PanZk.HolMeta.Defs

/-!
`subst`: the checker's memoized `substTy` and `substTm` compute type
instantiation followed by substitution for free variables, on erased terms.
-/

namespace PanZk.HolMeta

open PanZk.OpenTheory
open Std

/-- The erased type substitution a map of type variables stands for. -/
def sigE (sigma : HashMap String HolType) : String → HolType :=
  fun n => match sigma.get? n with
    | some ty => eraseTy ty
    | none => .mk 0 (.var n)

/-- Every type in the map is interned. -/
def SigOk (s : Store) (sigma : HashMap String HolType) : Prop :=
  ∀ n ty, sigma.get? n = some ty → tyImage s ty

def TyRel (sigma : HashMap String HolType) (s : Store) (t r : HolType) : Prop :=
  tyImage s r ∧ eraseTy r = tySubst (sigE sigma) (eraseTy t)

def TyListRel (sigma : HashMap String HolType) (s : Store) (ts rs : List HolType) : Prop :=
  (∀ r, r ∈ rs → tyImage s r) ∧ eraseTyList rs = tySubstList (sigE sigma) (eraseTyList ts)

def TyCacheOk (sigma : HashMap String HolType) (s : Store) : Prop :=
  ∀ id r, s.tyCache.get? id = some r → ∃ t, tyImage s t ∧ t.id = id ∧ TyRel sigma s t r

theorem TyRel.mono {sigma : HashMap String HolType} {s s' : Store} {t r : HolType}
    (h : Ext s s') (hr : TyRel sigma s t r) : TyRel sigma s' t r :=
  ⟨h.ty _ hr.1, hr.2⟩

theorem TyCacheOk.mono {sigma : HashMap String HolType} {s s' : Store} (h : Ext s s')
    (hc : SameCache s s') (ho : TyCacheOk sigma s) : TyCacheOk sigma s' := by
  intro id r hg
  rw [hc.ty] at hg
  obtain ⟨t, ht, hid, hr⟩ := ho id r hg
  exact ⟨t, h.ty _ ht, hid, hr.mono h⟩

theorem SigOk.mono {sigma : HashMap String HolType} {s s' : Store} (h : Ext s s')
    (ho : SigOk s sigma) : SigOk s' sigma :=
  fun n ty hg => h.ty _ (ho n ty hg)

theorem ty_record_ok {id : Nat} {r r₀ : HolType} {s₁ s' : Store}
    (h : ((EStateM.modifyGet fun s : Store =>
        (PUnit.unit, { s with tyCache := s.tyCache.insert id r₀ })).bind
      fun _ => (EStateM.pure r₀ : M HolType)) s₁ = .ok r s') :
    r₀ = r ∧ s' = { s₁ with tyCache := s₁.tyCache.insert id r₀ } := by
  simp only [EStateM.bind, EStateM.modifyGet, EStateM.pure] at h
  cases h
  exact ⟨rfl, rfl⟩

/-- Only the type memo table changed. -/
structure TyStep (s s' : Store) : Prop where
  ext : Ext s s'
  tm : s'.tmCache = s.tmCache

theorem TyStep.refl (s : Store) : TyStep s s := ⟨Ext.refl s, rfl⟩

theorem TyStep.trans {a b c : Store} (h₁ : TyStep a b) (h₂ : TyStep b c) : TyStep a c :=
  ⟨h₁.ext.trans h₂.ext, h₂.tm.trans h₁.tm⟩

theorem ty_finish {sigma : HashMap String HolType} {s s₁ : Store} {t r : HolType}
    (hs₁ : StoreOk s₁) (e : TyStep s s₁) (ho₁ : TyCacheOk sigma s₁) (ht : tyImage s t)
    (hr : TyRel sigma s₁ t r) :
    let s' : Store := { s₁ with tyCache := s₁.tyCache.insert t.id r }
    StoreOk s' ∧ TyStep s s' ∧ TyCacheOk sigma s' ∧ TyRel sigma s' t r := by
  intro s'
  have hext : Ext s₁ s' := ⟨fun _ h => h, fun _ h => h, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨⟨⟨hs₁.inv.tmLt, hs₁.inv.tmKeyOk, hs₁.inv.tmUniq, hs₁.inv.tyLt, hs₁.inv.tyKeyOk,
    hs₁.inv.tyUniq⟩, hs₁.tmOk, hs₁.tyOk⟩, e.trans ⟨hext, rfl⟩, ?_, hr⟩
  intro id r' hg
  simp only [s'] at hg
  rw [Std.HashMap.get?_insert] at hg
  split at hg
  · rename_i hkey
    have hkey' : t.id = id := eq_of_beq hkey
    cases hg
    exact ⟨t, e.ext.ty _ ht, hkey', hr⟩
  · exact ho₁ id r' hg

theorem substTy_rel (sigma : HashMap String HolType) : ∀ (n : Nat),
    (∀ (t : HolType), sizeOf t ≤ n → ∀ (s s' : Store) (r : HolType),
      StoreOk s → SigOk s sigma → tyImage s t → TyCacheOk sigma s →
      substTy sigma t s = .ok r s' →
      StoreOk s' ∧ TyStep s s' ∧ TyCacheOk sigma s' ∧ TyRel sigma s' t r) ∧
    (∀ (ts : List HolType), sizeOf ts ≤ n → ∀ (s s' : Store) (rs : List HolType),
      StoreOk s → SigOk s sigma → (∀ t, t ∈ ts → tyImage s t) → TyCacheOk sigma s →
      substTyList sigma ts s = .ok rs s' →
      StoreOk s' ∧ TyStep s s' ∧ TyCacheOk sigma s' ∧ TyListRel sigma s' ts rs) := by
  intro n
  induction n with
  | zero =>
    refine ⟨?_, ?_⟩
    · intro t hsz
      cases t
      simp at hsz
    · intro ts hsz
      cases ts <;> simp at hsz
  | succ n ih =>
    obtain ⟨ihT, ihL⟩ := ih
    refine ⟨?_, ?_⟩
    · intro t hsz s s' r hs hsig ht ho h
      obtain ⟨i, kind⟩ := t
      have hn := hs.tyOk _ ht
      cases hg : s.tyCache.get? i with
      | some r' =>
        unfold substTy at h
        simp only [bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure, modify,
          modifyGet, MonadStateOf.modifyGet, HolType.id] at h
        rw [hg] at h
        obtain ⟨hp₁, hp₂⟩ := pure_ok h
        subst hp₁ hp₂
        obtain ⟨t', ht', hid, hr⟩ := ho i r' hg
        rw [hs.inv.tyUniq t' _ ht' ht hid] at hr
        exact ⟨hs, TyStep.refl s, ho, hr⟩
      | none =>
        cases kind with
        | var v =>
          unfold substTy at h
          simp only [bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure,
            modify, modifyGet, MonadStateOf.modifyGet, HolType.id] at h
          rw [hg] at h
          dsimp only at h
          obtain ⟨r₀, s₁, hx, hrec⟩ := ebind_ok h
          obtain ⟨hp₁, hp₂⟩ := pure_ok hx
          subst hp₁ hp₂
          obtain ⟨hq₁, hq₂⟩ := ty_record_ok hrec
          subst hq₁ hq₂
          refine ty_finish hs (TyStep.refl s) ho ht ?_
          cases hgs : sigma.get? v with
          | some ty =>
            have hgs' : sigma[v]? = some ty := hgs
            have hd : sigma.getD v (HolType.mk i (.var v)) = ty := by
              rw [HashMap.getD_eq_getD_getElem?, hgs']
              rfl
            rw [hd]
            exact ⟨hsig v ty hgs, by simp [eraseTy, eraseTyKind, tySubst, sigE, hgs']⟩
          | none =>
            have hgs' : sigma[v]? = none := hgs
            have hd : sigma.getD v (HolType.mk i (.var v)) = HolType.mk i (.var v) := by
              rw [HashMap.getD_eq_getD_getElem?, hgs']
              rfl
            rw [hd]
            exact ⟨ht, by simp [eraseTy, eraseTyKind, tySubst, sigE, hgs']⟩
        | op name prov args =>
          unfold substTy at h
          simp only [bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure,
            modify, modifyGet, MonadStateOf.modifyGet, HolType.id] at h
          rw [hg] at h
          dsimp only at h
          have hsz' : sizeOf (HolType.mk i (.op name prov args)) =
              1 + sizeOf i + (1 + sizeOf name + sizeOf prov + sizeOf args) := by simp
          obtain ⟨args', s₁, hx₁, h₁⟩ := ebind_ok h
          obtain ⟨hs₁, e₁, ho₁, rl⟩ := ihL args (by omega) s s₁ args' hs hsig hn.2 ho hx₁
          obtain ⟨r₀, s₂, hx₂, hrec⟩ := ebind_ok h₁
          obtain ⟨hq₁, hq₂⟩ := ty_record_ok hrec
          subst hq₁ hq₂
          obtain ⟨hs₂, e₂, hri, hrk⟩ := internTy_rel hs₁ (kind := .op name prov args')
            ⟨TyProvOk.mono e₁.ext hn.1, rl.1⟩ hx₂
          refine ty_finish hs₂ (e₁.trans ⟨e₂, (internTy_cache hx₂).tm⟩)
            (ho₁.mono e₂ (internTy_cache hx₂)) ht ⟨hri, ?_⟩
          rw [eraseTy_kind hrk, eraseTyKind, rl.2]
          simp [eraseTy, eraseTyKind, tySubst]
    · intro ts hsz s s' rs hs hsig ht ho h
      cases ts with
      | nil =>
        unfold substTyList at h
        obtain ⟨hp₁, hp₂⟩ := pure_ok h
        subst hp₁ hp₂
        exact ⟨hs, TyStep.refl s, ho, fun _ hr => (by cases hr), rfl⟩
      | cons u us =>
        unfold substTyList at h
        have hsz' : sizeOf (u :: us) = 1 + sizeOf u + sizeOf us := by simp
        obtain ⟨u', s₁, hx₁, h₁⟩ := bind_ok h
        obtain ⟨hs₁, e₁, ho₁, ru⟩ :=
          ihT u (by omega) s s₁ u' hs hsig (ht u List.mem_cons_self) ho hx₁
        obtain ⟨us', s₂, hx₂, h₂⟩ := bind_ok h₁
        obtain ⟨hs₂, e₂, ho₂, rus⟩ := ihL us (by omega) s₁ s₂ us' hs₁ (hsig.mono e₁.ext)
          (fun t ht' => e₁.ext.ty _ (ht t (List.mem_cons_of_mem _ ht'))) ho₁ hx₂
        obtain ⟨hp₁, hp₂⟩ := pure_ok h₂
        subst hp₁ hp₂
        refine ⟨hs₂, e₁.trans e₂, ho₂, ?_, ?_⟩
        · intro r hr
          cases hr with
          | head => exact e₂.ext.ty _ ru.1
          | tail _ hr => exact rus.1 r hr
        · simp only [eraseTyList, tySubstList, ru.2, rus.2]

/-!
## `substTm`
-/

open Classical in
/-- The substitution for free variables a map of replacements stands for. A
variable of erased type `τ` is replaced when the map has an entry under its
name and the identifier of a type that erases to `τ`. -/
noncomputable def thetaOf (smap : HashMap TmVarKey Term) : FvMap := fun n τ =>
  if h : ∃ rep : Term, (∃ tid, smap.get? ⟨n, tid⟩ = some rep ∧ rep.typeOf.id = tid) ∧
      Nonempty (Wt [] (eraseTm rep) τ) then
    some ⟨eraseTm (Classical.choose h), Classical.choice (Classical.choose_spec h).2⟩
  else none

/-- Every replacement is interned, closed and well typed. -/
def SmapOk (s : Store) (smap : HashMap TmVarKey Term) : Prop :=
  ∀ key rep, smap.get? key = some rep → TmIn s [] rep

theorem SmapOk.mono {smap : HashMap TmVarKey Term} {s s' : Store} (h : Ext s s')
    (ho : SmapOk s smap) : SmapOk s' smap :=
  fun key rep hg => (ho key rep hg).mono h

open Classical in
theorem theta_some {s : Store} (hs : StoreOk s) {smap : HashMap TmVarKey Term}
    (hsm : SmapOk s smap) {n : OTName} {rep : Term}
    (hg : smap.get? ⟨n, rep.typeOf.id⟩ = some rep) {τ : HolType}
    (hτ : eraseTy rep.typeOf = τ) :
    ∃ p, thetaOf smap n τ = some p ∧ p.1 = eraseTm rep := by
  subst hτ
  have hrep := hsm _ _ hg
  have h : ∃ rep' : Term, (∃ tid, smap.get? ⟨n, tid⟩ = some rep' ∧ rep'.typeOf.id = tid) ∧
      Nonempty (Wt [] (eraseTm rep') (eraseTy rep.typeOf)) :=
    ⟨rep, ⟨_, hg, rfl⟩, hrep.2⟩
  refine ⟨_, dite_eq_left h, ?_⟩
  obtain ⟨⟨tid, hg', hid⟩, ⟨w⟩⟩ := Classical.choose_spec h
  have hrep' := hsm _ _ hg'
  have hty : rep.typeOf = (Classical.choose h).typeOf :=
    eraseTy_inj hs (typeOf_image hs hrep.1) (typeOf_image hs hrep'.1) (wt_erase_typeOf w)
  rw [← hid, ← hty, hg] at hg'
  show eraseTm (Classical.choose h) = eraseTm rep
  rw [← Option.some.inj hg']

open Classical in
theorem theta_none {s : Store} (hs : StoreOk s) {smap : HashMap TmVarKey Term}
    (hsm : SmapOk s smap) {n : OTName} {T : HolType} (hT : tyImage s T)
    (hg : smap.get? ⟨n, T.id⟩ = none) : thetaOf smap n (eraseTy T) = none := by
  refine dite_eq_right ?_
  intro ⟨rep, ⟨tid, hg', hid⟩, ⟨w⟩⟩
  have hrep := hsm _ _ hg'
  have hty : T = rep.typeOf := eraseTy_inj hs hT (typeOf_image hs hrep.1) (wt_erase_typeOf w)
  rw [← hid, ← hty, hg] at hg'
  cases hg'

def TmRel (sigma : HashMap String HolType) (smap : HashMap TmVarKey Term) (s : Store)
    (t r : Term) : Prop :=
  tmImage s r ∧
    eraseTm r = fvSubst (thetaOf smap) (tmTySubst (sigE sigma) (eraseTm t)) ∧
    eraseTy r.typeOf = tySubst (sigE sigma) (eraseTy t.typeOf)

def TmCacheOk (sigma : HashMap String HolType) (smap : HashMap TmVarKey Term)
    (s : Store) : Prop :=
  ∀ id r, s.tmCache.get? id = some r →
    ∃ t, tmImage s t ∧ t.id = id ∧ TmRel sigma smap s t r

theorem TmRel.mono {sigma : HashMap String HolType} {smap : HashMap TmVarKey Term}
    {s s' : Store} {t r : Term} (h : Ext s s') (hr : TmRel sigma smap s t r) :
    TmRel sigma smap s' t r :=
  ⟨h.tm _ hr.1, hr.2⟩

theorem TmCacheOk.mono {sigma : HashMap String HolType} {smap : HashMap TmVarKey Term}
    {s s' : Store} (h : Ext s s') (hc : s'.tmCache = s.tmCache)
    (ho : TmCacheOk sigma smap s) : TmCacheOk sigma smap s' := by
  intro id r hg
  rw [hc] at hg
  obtain ⟨t, ht, hid, hr⟩ := ho id r hg
  exact ⟨t, h.tm _ ht, hid, hr.mono h⟩

theorem tm_record_ok {id : Nat} {r r₀ : Term} {s₁ s' : Store}
    (h : ((EStateM.modifyGet fun s : Store =>
        (PUnit.unit, { s with tmCache := s.tmCache.insert id r₀ })).bind
      fun _ => (EStateM.pure r₀ : M Term)) s₁ = .ok r s') :
    r₀ = r ∧ s' = { s₁ with tmCache := s₁.tmCache.insert id r₀ } := by
  simp only [EStateM.bind, EStateM.modifyGet, EStateM.pure] at h
  cases h
  exact ⟨rfl, rfl⟩

theorem tm_finish {sigma : HashMap String HolType} {smap : HashMap TmVarKey Term}
    {s s₁ : Store} {t r : Term}
    (hs₁ : StoreOk s₁) (e : Ext s s₁) (hty : TyCacheOk sigma s₁)
    (ho₁ : TmCacheOk sigma smap s₁) (ht : tmImage s t) (hr : TmRel sigma smap s₁ t r) :
    let s' : Store := { s₁ with tmCache := s₁.tmCache.insert t.id r }
    StoreOk s' ∧ Ext s s' ∧ TyCacheOk sigma s' ∧ TmCacheOk sigma smap s' ∧
      TmRel sigma smap s' t r := by
  intro s'
  have hext : Ext s₁ s' := ⟨fun _ h => h, fun _ h => h, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨⟨⟨hs₁.inv.tmLt, hs₁.inv.tmKeyOk, hs₁.inv.tmUniq, hs₁.inv.tyLt, hs₁.inv.tyKeyOk,
    hs₁.inv.tyUniq⟩, hs₁.tmOk, hs₁.tyOk⟩, e.trans hext, hty, ?_, hr⟩
  intro id r' hg
  simp only [s'] at hg
  rw [Std.HashMap.get?_insert] at hg
  split at hg
  · rename_i hkey
    have hkey' : t.id = id := eq_of_beq hkey
    cases hg
    exact ⟨t, e.tm _ ht, hkey', hr⟩
  · exact ho₁ id r' hg

theorem substTm_rel (sigma : HashMap String HolType) (smap : HashMap TmVarKey Term) :
    ∀ (n : Nat) (t : Term), sizeOf t ≤ n → ∀ (s s' : Store) (r : Term) (Γ : List HolType),
    StoreOk s → SigOk s sigma → SmapOk s smap → TmIn s Γ t → TyCacheOk sigma s →
    TmCacheOk sigma smap s → substTm sigma smap t s = .ok r s' →
    StoreOk s' ∧ Ext s s' ∧ TyCacheOk sigma s' ∧ TmCacheOk sigma smap s' ∧
      TmRel sigma smap s' t r := by
  intro n
  induction n with
  | zero =>
    intro t hsz
    cases t
    simp at hsz
  | succ n ih =>
    intro t hsz s s' r Γ hs hsig hsm ht hoy ho h
    obtain ⟨i, kind⟩ := t
    have hn := hs.tmOk _ ht.1
    cases hg : s.tmCache.get? i with
    | some r' =>
      unfold substTm at h
      simp only [bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure, modify,
        modifyGet, MonadStateOf.modifyGet, Term.id] at h
      rw [hg] at h
      obtain ⟨hp₁, hp₂⟩ := pure_ok h
      subst hp₁ hp₂
      obtain ⟨t', ht', hid, hr⟩ := ho i r' hg
      rw [hs.inv.tmUniq t' _ ht' ht.1 hid] at hr
      exact ⟨hs, Ext.refl s, hoy, ho, hr⟩
    | none =>
      cases kind with
      | const name prov ty =>
        unfold substTm at h
        simp only [bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure, modify,
          modifyGet, MonadStateOf.modifyGet, Term.id] at h
        rw [hg] at h
        dsimp only at h
        obtain ⟨ty', s₁, hx₁, h₁⟩ := ebind_ok h
        obtain ⟨hs₁, e₁, hoy₁, rty⟩ :=
          (substTy_rel sigma (sizeOf ty)).1 ty (Nat.le_refl _) s s₁ ty' hs hsig hn.2.1 hoy hx₁
        obtain ⟨r₀, s₂, hx₂, hrec⟩ := ebind_ok h₁
        obtain ⟨hq₁, hq₂⟩ := tm_record_ok hrec
        subst hq₁ hq₂
        obtain ⟨hs₂, e₂, hri, hrk⟩ := internTm_rel hs₁ (kind := .const name prov ty')
          ⟨CProvOk.mono e₁.ext hn.1, rty.1, by rw [rty.2]; exact hn.2.2.inst _⟩ hx₂
        have hc₂ := internTm_cache hx₂
        refine tm_finish hs₂ (e₁.ext.trans e₂) (hoy₁.mono e₂ hc₂)
          ((ho.mono e₁.ext e₁.tm).mono e₂ hc₂.tm) ht.1 ⟨hri, ?_, ?_⟩
        · rw [eraseTm_kind hrk, eraseTKind, rty.2]
          simp [eraseTm, eraseTKind, tmTySubst, fvSubst]
        · rw [typeOf_const hrk, rty.2]
          rfl
      | bvar j ty =>
        unfold substTm at h
        simp only [bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure, modify,
          modifyGet, MonadStateOf.modifyGet, Term.id] at h
        rw [hg] at h
        dsimp only at h
        obtain ⟨ty', s₁, hx₁, h₁⟩ := ebind_ok h
        obtain ⟨hs₁, e₁, hoy₁, rty⟩ :=
          (substTy_rel sigma (sizeOf ty)).1 ty (Nat.le_refl _) s s₁ ty' hs hsig hn hoy hx₁
        obtain ⟨r₀, s₂, hx₂, hrec⟩ := ebind_ok h₁
        obtain ⟨hq₁, hq₂⟩ := tm_record_ok hrec
        subst hq₁ hq₂
        obtain ⟨hs₂, e₂, hri, hrk⟩ := internTm_rel hs₁ (kind := .bvar j ty') rty.1 hx₂
        have hc₂ := internTm_cache hx₂
        refine tm_finish hs₂ (e₁.ext.trans e₂) (hoy₁.mono e₂ hc₂)
          ((ho.mono e₁.ext e₁.tm).mono e₂ hc₂.tm) ht.1 ⟨hri, ?_, ?_⟩
        · rw [eraseTm_kind hrk, eraseTKind, rty.2]
          simp [eraseTm, eraseTKind, tmTySubst, fvSubst]
        · rw [typeOf_bvar hrk, rty.2]
          rfl
      | fvar name ty =>
        unfold substTm at h
        simp only [bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure, modify,
          modifyGet, MonadStateOf.modifyGet, Term.id] at h
        rw [hg] at h
        dsimp only at h
        obtain ⟨ty', s₁, hx₁, h₁⟩ := ebind_ok h
        obtain ⟨hs₁, e₁, hoy₁, rty⟩ :=
          (substTy_rel sigma (sizeOf ty)).1 ty (Nat.le_refl _) s s₁ ty' hs hsig hn hoy hx₁
        have ho₁ := ho.mono e₁.ext e₁.tm
        have hsm₁ := hsm.mono e₁.ext
        cases hgs : smap.get? ⟨name, ty'.id⟩ with
        | some rep =>
          rw [hgs] at h₁
          dsimp only at h₁
          by_cases hbad : (rep.typeOf.id != ty'.id) = true
          · rw [if_pos hbad] at h₁
            obtain ⟨_, _, hthrow, _⟩ := ebind_ok h₁
            exact (throw_ok hthrow).elim
          · rw [if_neg hbad] at h₁
            obtain ⟨r₀, s₂, hx₂, hrec⟩ := ebind_ok h₁
            obtain ⟨hp₁, hp₂⟩ := pure_ok hx₂
            subst hp₁ hp₂
            obtain ⟨hq₁, hq₂⟩ := tm_record_ok hrec
            subst hq₁ hq₂
            have hrep := hsm₁ _ _ hgs
            have hrty : rep.typeOf = ty' :=
              hs₁.inv.tyUniq _ _ (typeOf_image hs₁ hrep.1) rty.1 (by simpa using hbad)
            rw [← hrty] at hgs
            obtain ⟨p, hp, hpe⟩ := theta_some hs₁ hsm₁ hgs (hrty ▸ rty.2)
            refine tm_finish hs₁ e₁.ext hoy₁ ho₁ ht.1 ⟨hrep.1, ?_, ?_⟩
            · simp [eraseTm, eraseTKind, tmTySubst, fvSubst, hp, hpe]
            · rw [hrty, rty.2]
              rfl
        | none =>
          rw [hgs] at h₁
          dsimp only at h₁
          obtain ⟨r₀, s₂, hx₂, hrec⟩ := ebind_ok h₁
          obtain ⟨hq₁, hq₂⟩ := tm_record_ok hrec
          subst hq₁ hq₂
          obtain ⟨hs₂, e₂, hri, hrk⟩ := internTm_rel hs₁ (kind := .fvar name ty') rty.1 hx₂
          have hc₂ := internTm_cache hx₂
          have hnone := theta_none hs₁ hsm₁ rty.1 hgs
          rw [rty.2] at hnone
          refine tm_finish hs₂ (e₁.ext.trans e₂) (hoy₁.mono e₂ hc₂) (ho₁.mono e₂ hc₂.tm) ht.1
            ⟨hri, ?_, ?_⟩
          · rw [eraseTm_kind hrk, eraseTKind, rty.2]
            simp [eraseTm, eraseTKind, tmTySubst, fvSubst, hnone]
          · rw [typeOf_fvar hrk, rty.2]
            rfl
      | app f a ty =>
        unfold substTm at h
        simp only [bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure, modify,
          modifyGet, MonadStateOf.modifyGet, Term.id] at h
        rw [hg] at h
        dsimp only at h
        have hsz' : sizeOf (Term.mk i (.app f a ty)) =
            1 + sizeOf i + (1 + sizeOf f + sizeOf a + sizeOf ty) := by simp
        obtain ⟨hf, ha⟩ := tmIn_app hs ht rfl
        have htyeq := tmIn_app_ty ht rfl
        obtain ⟨f', s₁, hx₁, h₁⟩ := ebind_ok h
        obtain ⟨hs₁, e₁, hoy₁, ho₁, rf⟩ :=
          ih f (by omega) s s₁ f' Γ hs hsig hsm hf hoy ho hx₁
        obtain ⟨a', s₂, hx₂, h₂⟩ := ebind_ok h₁
        obtain ⟨hs₂, e₂, hoy₂, ho₂, ra⟩ :=
          ih a (by omega) s₁ s₂ a' Γ hs₁ (hsig.mono e₁) (hsm.mono e₁) (ha.mono e₁) hoy₁ ho₁ hx₂
        obtain ⟨r₀, s₃, hx₃, hrec⟩ := ebind_ok h₂
        obtain ⟨hq₁, hq₂⟩ := tm_record_ok hrec
        subst hq₁ hq₂
        obtain ⟨hs₃, e₃, hri, cod, hcod, hrk⟩ := mkApp_rel hs₂ (e₂.tm _ rf.1) ra.1 hx₃
        have hc₃ := mkApp_cache hx₃
        have hce : eraseTy cod = tySubst (sigE sigma) (eraseTy ty) := by
          have h₁ := eraseTy_arrow_kind hcod
          rw [rf.2.2, htyeq, tySubst_arrow] at h₁
          exact ((arrowAt_inj h₁).2.2).symm
        refine tm_finish hs₃ ((e₁.trans e₂).trans e₃) (hoy₂.mono e₃ hc₃)
          (ho₂.mono e₃ hc₃.tm) ht.1 ⟨hri, ?_, ?_⟩
        · rw [eraseTm_kind hrk, eraseTKind, rf.2.1, ra.2.1, hce]
          simp [eraseTm, eraseTKind, tmTySubst, fvSubst]
        · rw [typeOf_app hrk, hce]
          rfl
      | abs bty body ty =>
        unfold substTm at h
        simp only [bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure, modify,
          modifyGet, MonadStateOf.modifyGet, Term.id] at h
        rw [hg] at h
        dsimp only at h
        have hsz' : sizeOf (Term.mk i (.abs bty body ty)) =
            1 + sizeOf i + (1 + sizeOf bty + sizeOf body + sizeOf ty) := by simp
        obtain ⟨hbty, htyi, hbody, htye⟩ := tmIn_abs hs ht rfl
        obtain ⟨bty', s₁, hx₁, h₁⟩ := ebind_ok h
        obtain ⟨hs₁, e₁, hoy₁, rbty⟩ :=
          (substTy_rel sigma (sizeOf bty)).1 bty (Nat.le_refl _) s s₁ bty' hs hsig hbty hoy hx₁
        obtain ⟨body', s₂, hx₂, h₂⟩ := ebind_ok h₁
        obtain ⟨hs₂, e₂, hoy₂, ho₂, rb⟩ :=
          ih body (by omega) s₁ s₂ body' (eraseTy bty :: Γ) hs₁ (hsig.mono e₁.ext)
            (hsm.mono e₁.ext) (hbody.mono e₁.ext) hoy₁ (ho.mono e₁.ext e₁.tm) hx₂
        obtain ⟨r₀, s₃, hx₃, hrec⟩ := ebind_ok h₂
        obtain ⟨hq₁, hq₂⟩ := tm_record_ok hrec
        subst hq₁ hq₂
        obtain ⟨hs₃, e₃, hri, ty', hty', hrk⟩ := mkAbs_rel hs₂ (e₂.ty _ rbty.1) rb.1 hx₃
        have hc₃ := mkAbs_cache hx₃
        have hte : eraseTy ty' = tySubst (sigE sigma) (eraseTy ty) := by
          rw [eraseTy_arrow_kind hty', rbty.2, rb.2.2, htye, tySubst_arrow]
        refine tm_finish hs₃ ((e₁.ext.trans e₂).trans e₃) (hoy₂.mono e₃ hc₃)
          (ho₂.mono e₃ hc₃.tm) ht.1 ⟨hri, ?_, ?_⟩
        · rw [eraseTm_kind hrk, eraseTKind, rbty.2, rb.2.1, hte]
          simp [eraseTm, eraseTKind, tmTySubst, fvSubst]
        · rw [typeOf_abs hrk, hte]
          rfl

/-!
## `subst`
-/

/-- A loop that threads the store: `J` holds of the processed prefix. -/
theorem forIn_prefix {α β : Type} (J : List α → β → Store → Prop)
    (f : α → β → M (ForInStep β)) : ∀ (xs pre : List α),
    (∀ x b s r s' pre', x ∈ xs → J pre' b s → f x b s = .ok r s' →
      ∃ b', r = .yield b' ∧ J (pre' ++ [x]) b' s') →
    ∀ (b b' : β) (s s' : Store), J pre b s → forIn xs b f s = .ok b' s' →
      J (pre ++ xs) b' s' := by
  intro xs
  induction xs with
  | nil =>
    intro pre _ b b' s s' hb h
    simp only [List.forIn_nil] at h
    obtain ⟨hp, hs⟩ := pure_ok h
    subst hp hs
    simpa using hb
  | cons x xs ih =>
    intro pre hf b b' s s' hb h
    simp only [List.forIn_cons] at h
    obtain ⟨r, s₁, hx, k⟩ := bind_ok h
    obtain ⟨b₁, rfl, hb₁⟩ := hf x b s r s₁ pre List.mem_cons_self hb hx
    have := ih (pre ++ [x]) (fun y b s r s' pre' hy => hf y b s r s' pre' (List.mem_cons_of_mem _ hy))
      b₁ b' s₁ s' hb₁ k
    simpa using this

theorem ite_pure_ok {β : Type} {c : Bool} {A B : β} {s s' : Store} {r : β}
    (h : (if c = true then (pure A : M β) else pure B) s = .ok r s') :
    s' = s ∧ (r = A ∨ r = B) := by
  cases c
  · obtain ⟨hp, hs⟩ := pure_ok h
    exact ⟨hs.symm, Or.inr hp.symm⟩
  · obtain ⟨hp, hs⟩ := pure_ok h
    exact ⟨hs.symm, Or.inl hp.symm⟩

theorem ruleSubst_rel {s s' : Store} {tyPairs : List (String × HolType)}
    {tmPairs : List ((OTName × HolType) × Term)} {th₁ th : Thm} (hs : StoreOk s)
    (hty : ∀ p, p ∈ tyPairs → tyImage s p.2) (htm : ∀ p, p ∈ tmPairs → TmIn s [] p.2)
    (t₁ : ThmOk s th₁) (h : ruleSubst tyPairs tmPairs th₁ s = .ok th s') :
    StoreOk s' ∧ Ext s s' ∧ ThmOk s' th := by
  unfold ruleSubst at h
  obtain ⟨u, s₀, hmod, k₀⟩ := bind_ok h
  clear h
  have hs₀e : s₀ = { s with tyCache := ∅, tmCache := ∅ } := by
    cases hmod
    rfl
  subst hs₀e
  have hs₀ : StoreOk { s with tyCache := ∅, tmCache := ∅ } :=
    ⟨⟨hs.inv.tmLt, hs.inv.tmKeyOk, hs.inv.tmUniq, hs.inv.tyLt, hs.inv.tyKeyOk,
      hs.inv.tyUniq⟩, hs.tmOk, hs.tyOk⟩
  have e₀ : Ext s { s with tyCache := ∅, tmCache := ∅ } :=
    ⟨fun _ h => h, fun _ h => h, rfl, rfl, rfl, rfl, rfl⟩
  generalize hS : ({ s with tyCache := ∅, tmCache := ∅ } : Store) = S at k₀ hs₀ e₀
  have hSty : S.tyCache = ∅ := by rw [← hS]
  have hStm : S.tmCache = ∅ := by rw [← hS]
  clear hS hmod
  try dsimp only at k₀
  -- the map of type variables
  obtain ⟨sigma, s₁, hl₁, k₁⟩ := bind_ok k₀
  clear k₀
  obtain ⟨hse, hsig⟩ := forIn_inv (fun sg : HashMap String HolType => SigOk S sg) _ S tyPairs
    (by
      intro x b r s' hxm hb hx
      obtain ⟨name, ty⟩ := x
      obtain ⟨hp, hs'⟩ := pure_ok hx
      refine ⟨hs'.symm, _, hp.symm, ?_⟩
      intro n ty' hg
      rw [HashMap.get?_insert] at hg
      split at hg
      · cases hg
        exact e₀.ty _ (hty _ hxm)
      · exact hb n ty' hg) ∅ sigma s₁ (fun n ty hg => by simp at hg) hl₁
  have hse' := hse.symm
  subst hse'
  clear hl₁
  try dsimp only at k₁
  -- identity pairs dropped
  obtain ⟨sigma', s₂, hl₂, k₂⟩ := bind_ok k₁
  clear k₁
  obtain ⟨hse, hsig'⟩ := forIn_inv (fun sg : HashMap String HolType => SigOk S sg) _ S
    sigma.toList (by
      intro x b r s' hxm hb hx
      obtain ⟨name, ty⟩ := x
      have hxt : tyImage S ty := hsig name ty (HashMap.mem_toList_iff_getElem?_eq_some.mp hxm)
      obtain ⟨hs', hr⟩ := ite_pure_ok hx
      cases hr with
      | inl hr =>
        refine ⟨hs', _, hr, ?_⟩
        intro n ty' hg
        rw [HashMap.get?_insert] at hg
        split at hg
        · cases hg
          exact hxt
        · exact hb n ty' hg
      | inr hr => exact ⟨hs', _, hr, hb⟩) ∅ sigma' s₂ (fun n ty hg => by simp at hg) hl₂
  have hse' := hse.symm
  subst hse'
  clear hl₂
  try dsimp only at k₂
  -- the map of replacements
  obtain ⟨smap, s₃, hl₃, k₃⟩ := bind_ok k₂
  clear k₂
  obtain ⟨hse, hsm⟩ := forIn_inv (fun sm : HashMap TmVarKey Term => SmapOk S sm) _ S tmPairs
    (by
      intro x b r s' hxm hb hx
      obtain ⟨⟨vname, vty⟩, tm⟩ := x
      dsimp only at hx
      split at hx
      · obtain ⟨hp, hs'⟩ := pure_ok hx
        exact ⟨hs'.symm, _, hp.symm, hb⟩
      · split at hx
        · obtain ⟨_, _, hthrow, _⟩ := bind_ok hx
          exact (throw_ok hthrow).elim
        · obtain ⟨hp, hs'⟩ := pure_ok hx
          refine ⟨hs'.symm, _, hp.symm, ?_⟩
          intro key rep hg
          rw [HashMap.get?_insert] at hg
          split at hg
          · cases hg
            exact (htm _ hxm).mono e₀
          · exact hb key rep hg) ∅ smap s₃ (fun key rep hg => by simp at hg) hl₃
  have hse' := hse.symm
  subst hse'
  clear hl₃
  try dsimp only at k₃
  -- the hypotheses
  obtain ⟨hyps, s₄, hl₄, k₄⟩ := bind_ok k₃
  clear k₃
  have t₁S := t₁.mono e₀
  obtain ⟨⟨wc⟩, hbh⟩ := thmOk_isBool t₁S
  have hJ := forIn_prefix
    (fun (pre : List Term) (acc : List Term) (s₁ : Store) =>
      StoreOk s₁ ∧ Ext S s₁ ∧ TyCacheOk sigma' s₁ ∧ TmCacheOk sigma' smap s₁ ∧
        (∀ r, r ∈ acc → tmImage s₁ r) ∧
        acc.map eraseTm = pre.map
          (fun x => fvSubst (thetaOf smap) (tmTySubst (sigE sigma') (eraseTm x))))
    _ th₁.hyps [] (by
      intro x b s₁ r s₂ pre' hxm hJ hx
      obtain ⟨hs₁, e₁, hoy₁, ho₁, hacc, hmap⟩ := hJ
      obtain ⟨r₀, s₃, hsub, kp⟩ := bind_ok hx
      obtain ⟨hp, hs'⟩ := pure_ok kp
      subst hs'
      obtain ⟨w⟩ := hbh x hxm
      have hxin : TmIn s₁ [] x := ⟨e₁.tm _ (t₁S.hyps x hxm), ⟨(wt_erase_typeOf w) ▸ w⟩⟩
      obtain ⟨hs₃, e₃, hoy₃, ho₃, rr⟩ := substTm_rel sigma' smap (sizeOf x) x (Nat.le_refl _)
        s₁ s₃ r₀ [] hs₁ (hsig'.mono e₁) (hsm.mono e₁) hxin hoy₁ ho₁ hsub
      refine ⟨_, hp.symm, hs₃, e₁.trans e₃, hoy₃, ho₃, ?_, ?_⟩
      · intro r' hr'
        cases List.mem_append.mp hr' with
        | inl h' => exact e₃.tm _ (hacc r' h')
        | inr h' =>
          simp only [List.mem_singleton] at h'
          exact h' ▸ rr.1
      · simp only [List.map_append, hmap, List.map_cons, List.map_nil, rr.2.1])
    [] hyps S s₄
    ⟨hs₀, Ext.refl S, fun id r hg => (by simp [hSty] at hg),
      fun id r hg => (by simp [hStm] at hg), fun _ h => (by cases h), rfl⟩ hl₄
  obtain ⟨hs₄, e₄, hoy₄, ho₄, hacc, hmap⟩ := hJ
  simp only [List.nil_append] at hmap
  try dsimp only at k₄
  -- the conclusion
  obtain ⟨concl, s₅, hc, k₅⟩ := bind_ok k₄
  clear k₄
  have hcin : TmIn s₄ [] th₁.concl := ⟨e₄.tm _ t₁S.concl, ⟨(wt_erase_typeOf wc) ▸ wc⟩⟩
  obtain ⟨hs₅, e₅, _, _, rc⟩ := substTm_rel sigma' smap (sizeOf th₁.concl) th₁.concl
    (Nat.le_refl _) s₄ s₅ concl [] hs₄ (hsig'.mono e₄) (hsm.mono e₄) hcin hoy₄ ho₄ hc
  obtain ⟨hs₆, e₆, rfl⟩ := mkThm_rel hs₅ k₅
  have e₀₆ := ((e₀.trans e₄).trans e₅).trans e₆
  have hd := Deriv.instTm _ _ (thetaOf smap) (Deriv.instTy _ _ (sigE sigma') t₁.deriv)
  rw [← rc.2.1] at hd
  obtain ⟨_, hdb⟩ := deriv_wt hd
  have hmap' : hyps.map eraseTm =
      ((th₁.hyps.map eraseTm).map (tmTySubst (sigE sigma'))).map (fvSubst (thetaOf smap)) := by
    rw [hmap]
    simp [List.map_map]
  refine ⟨hs₆, e₀₆, thmOk_finish hs₆ (fun x hx => (e₅.trans e₆).tm _ (hacc x hx))
    (e₆.tm _ rc.1)
    (fun a ha => ⟨e₀₆.tm _ (t₁.axs a ha).1, fun x hx => e₀₆.tm _ ((t₁.axs a ha).2 x hx)⟩)
    (fun d hd' => DefOk.mono e₀₆ (t₁.defs d hd')) hd ?_ ?_ t₁.cover⟩
  · intro e he
    rw [hmap']
    exact he
  · intro x hx
    exact hdb _ (hmap' ▸ List.mem_map_of_mem hx)

end PanZk.HolMeta
