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

end PanZk.HolMeta
