import PanZk.HolMeta.Inst

/-!
`absThm` and `absTerm`: the checker's memoized `closeAt` computes `closeFv`
on erased terms, and `collectFree` finds every free variable.
-/

namespace PanZk.HolMeta

open PanZk.OpenTheory
open Classical

/-- `r` is `t` with the variable `name : ty` replaced by index `k`. -/
def CloseRel (name : OTName) (ty : HolType) (s : Store) (k : Nat) (t r : Term) : Prop :=
  tmImage s r ∧ r.typeOf = t.typeOf ∧
    eraseTm r = closeFv k name (eraseTy ty) (eraseTm t)

/-- Every entry of the closing memo table for `name : ty` is correct. -/
def CloseCacheOk (name : OTName) (ty : HolType) (s : Store) : Prop :=
  ∀ k id r, s.closeCache.get? ⟨k, name, ty.id, id⟩ = some r →
    ∃ t, tmImage s t ∧ t.id = id ∧ CloseRel name ty s k t r

theorem CloseRel.mono {name : OTName} {ty : HolType} {s s' : Store} {k : Nat} {t r : Term}
    (h : Ext s s') (hr : CloseRel name ty s k t r) : CloseRel name ty s' k t r :=
  ⟨h.tm _ hr.1, hr.2⟩

theorem CloseCacheOk.mono {name : OTName} {ty : HolType} {s s' : Store} (h : Ext s s')
    (hc : SameCache s s') (ho : CloseCacheOk name ty s) : CloseCacheOk name ty s' := by
  intro k id r hg
  rw [hc.close] at hg
  obtain ⟨t, ht, hid, hr⟩ := ho k id r hg
  exact ⟨t, h.tm _ ht, hid, hr.mono h⟩

theorem close_hit {name : OTName} {ty : HolType} {s : Store} {k : Nat} {t r : Term}
    (hs : StoreOk s) (ho : CloseCacheOk name ty s) (ht : tmImage s t)
    (hg : s.closeCache.get? ⟨k, name, ty.id, t.id⟩ = some r) : CloseRel name ty s k t r := by
  obtain ⟨t', ht', hid, hr⟩ := ho k t.id r hg
  rw [hs.inv.tmUniq t' t ht' ht hid] at hr
  exact hr

theorem close_record_ok {key : CloseKey} {r r₀ : Term} {s₁ s' : Store}
    (h : ((EStateM.modifyGet fun s : Store =>
        (PUnit.unit, { s with closeCache := s.closeCache.insert key r₀ })).bind
      fun _ => (EStateM.pure r₀ : M Term)) s₁ = .ok r s') :
    r₀ = r ∧ s' = { s₁ with closeCache := s₁.closeCache.insert key r₀ } := by
  simp only [EStateM.bind, EStateM.modifyGet, EStateM.pure] at h
  cases h
  exact ⟨rfl, rfl⟩

theorem close_finish {name : OTName} {ty : HolType} {s s₁ : Store} {k : Nat} {t r : Term}
    (hs₁ : StoreOk s₁) (e : Ext s s₁) (ho₁ : CloseCacheOk name ty s₁) (ht : tmImage s t)
    (hr : CloseRel name ty s₁ k t r) :
    let s' : Store := { s₁ with closeCache := s₁.closeCache.insert ⟨k, name, ty.id, t.id⟩ r }
    StoreOk s' ∧ Ext s s' ∧ CloseCacheOk name ty s' ∧ CloseRel name ty s' k t r := by
  intro s'
  have hext : Ext s₁ s' := ⟨fun _ h => h, fun _ h => h, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨⟨⟨hs₁.inv.tmLt, hs₁.inv.tmKeyOk, hs₁.inv.tmUniq, hs₁.inv.tyLt, hs₁.inv.tyKeyOk,
    hs₁.inv.tyUniq⟩, hs₁.tmOk, hs₁.tyOk⟩, e.trans hext, ?_, hr⟩
  intro k' id r' hg
  simp only [s'] at hg
  rw [Std.HashMap.get?_insert] at hg
  split at hg
  · rename_i hkey
    have hkey' : (⟨k, name, ty.id, t.id⟩ : CloseKey) = ⟨k', name, ty.id, id⟩ := eq_of_beq hkey
    cases hg
    simp only [CloseKey.mk.injEq, true_and] at hkey'
    obtain ⟨rfl, rfl⟩ := hkey'
    exact ⟨t, e.tm _ ht, rfl, hr⟩
  · exact ho₁ k' id r' hg

/-- On interned types the checker's variable test is the erased one. -/
theorem close_test {s : Store} (hs : StoreOk s) {n name : OTName} {tty ty : HolType}
    (h₁ : tyImage s tty) (h₂ : tyImage s ty) :
    (n == name && tty.id == ty.id) = true ↔ (n = name ∧ eraseTy tty = eraseTy ty) := by
  simp only [Bool.and_eq_true, beq_iff_eq]
  constructor
  · intro h
    exact ⟨h.1, by rw [hs.inv.tyUniq _ _ h₁ h₂ h.2]⟩
  · intro h
    exact ⟨h.1, by rw [eraseTy_inj hs h₁ h₂ h.2]⟩

theorem closeAt_rel (name : OTName) (ty : HolType) : ∀ (n : Nat) (t : Term), sizeOf t ≤ n →
    ∀ (k : Nat) (s s' : Store) (r : Term) (Γ : List HolType),
    StoreOk s → tyImage s ty → TmIn s Γ t → CloseCacheOk name ty s →
    closeAt k name ty t s = .ok r s' →
    StoreOk s' ∧ Ext s s' ∧ CloseCacheOk name ty s' ∧ CloseRel name ty s' k t r := by
  intro n
  induction n with
  | zero =>
    intro t hsz
    cases t
    simp at hsz
  | succ n ih =>
    intro t hsz k s s' r Γ hs hty ht ho h
    obtain ⟨i, kind⟩ := t
    have hn := hs.tmOk _ ht.1
    cases hg : s.closeCache.get? ⟨k, name, ty.id, i⟩ with
    | some r' =>
      unfold closeAt at h
      simp only [bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure, modify,
        modifyGet, MonadStateOf.modifyGet, Term.id] at h
      rw [hg] at h
      obtain ⟨hp₁, hp₂⟩ := pure_ok h
      subst hp₁ hp₂
      exact ⟨hs, Ext.refl s, ho, close_hit hs ho ht.1 hg⟩
    | none =>
      cases kind with
      | fvar m tty =>
        unfold closeAt at h
        simp only [bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure, modify,
          modifyGet, MonadStateOf.modifyGet, Term.id] at h
        rw [hg] at h
        dsimp only at h
        have htest := close_test (n := m) (name := name) hs hn hty
        by_cases hc : (m == name && tty.id == ty.id) = true
        · rw [if_pos hc] at h
          obtain ⟨r₀, s₁, hx, hrec⟩ := ebind_ok h
          obtain ⟨hq₁, hq₂⟩ := close_record_ok hrec
          subst hq₁ hq₂
          obtain ⟨hs₁, e₁, hri, hrk⟩ := internTm_rel hs (kind := .bvar k ty) hty hx
          have hc' : m = name ∧ tty.id = ty.id := by simpa using hc
          have htt : tty = ty := hs.inv.tyUniq _ _ hn hty hc'.2
          refine close_finish hs₁ e₁ (ho.mono e₁ (internTm_cache hx)) ht.1
            ⟨hri, (typeOf_bvar hrk).trans htt.symm, ?_⟩
          rw [eraseTm_kind hrk]
          simp [eraseTm, eraseTKind, closeFv, htest.mp hc]
        · rw [if_neg hc] at h
          obtain ⟨r₀, s₁, hx, hrec⟩ := ebind_ok h
          obtain ⟨hp₁, hp₂⟩ := pure_ok hx
          subst hp₁ hp₂
          obtain ⟨hq₁, hq₂⟩ := close_record_ok hrec
          subst hq₁ hq₂
          refine close_finish hs (Ext.refl s) ho ht.1 ⟨ht.1, rfl, ?_⟩
          have hne : ¬ (m = name ∧ eraseTy tty = eraseTy ty) := fun h' => hc (htest.mpr h')
          simp [eraseTm, eraseTKind, closeFv, hne]
      | bvar j tty =>
        unfold closeAt at h
        simp only [bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure, modify,
          modifyGet, MonadStateOf.modifyGet, Term.id] at h
        rw [hg] at h
        dsimp only at h
        obtain ⟨r₀, s₁, hx, hrec⟩ := ebind_ok h
        obtain ⟨hp₁, hp₂⟩ := pure_ok hx
        subst hp₁ hp₂
        obtain ⟨hq₁, hq₂⟩ := close_record_ok hrec
        subst hq₁ hq₂
        refine close_finish hs (Ext.refl s) ho ht.1 ⟨ht.1, rfl, ?_⟩
        simp [eraseTm, eraseTKind, closeFv]
      | const m prov tty =>
        unfold closeAt at h
        simp only [bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure, modify,
          modifyGet, MonadStateOf.modifyGet, Term.id] at h
        rw [hg] at h
        dsimp only at h
        obtain ⟨r₀, s₁, hx, hrec⟩ := ebind_ok h
        obtain ⟨hp₁, hp₂⟩ := pure_ok hx
        subst hp₁ hp₂
        obtain ⟨hq₁, hq₂⟩ := close_record_ok hrec
        subst hq₁ hq₂
        refine close_finish hs (Ext.refl s) ho ht.1 ⟨ht.1, rfl, ?_⟩
        simp [eraseTm, eraseTKind, closeFv]
      | app f a tty =>
        unfold closeAt at h
        simp only [bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure, modify,
          modifyGet, MonadStateOf.modifyGet, Term.id] at h
        rw [hg] at h
        dsimp only at h
        have hsz' : sizeOf (Term.mk i (.app f a tty)) =
            1 + sizeOf i + (1 + sizeOf f + sizeOf a + sizeOf tty) := by simp
        obtain ⟨hf, ha⟩ := tmIn_app hs ht rfl
        have htyeq := tmIn_app_ty ht rfl
        obtain ⟨f', s₁, hx₁, h₁⟩ := ebind_ok h
        obtain ⟨hs₁, e₁, ho₁, rf⟩ := ih f (by omega) k s s₁ f' Γ hs hty hf ho hx₁
        obtain ⟨a', s₂, hx₂, h₂⟩ := ebind_ok h₁
        obtain ⟨hs₂, e₂, ho₂, ra⟩ :=
          ih a (by omega) k s₁ s₂ a' Γ hs₁ (e₁.ty _ hty) (ha.mono e₁) ho₁ hx₂
        obtain ⟨r₀, s₃, hx₃, hrec⟩ := ebind_ok h₂
        obtain ⟨hq₁, hq₂⟩ := close_record_ok hrec
        subst hq₁ hq₂
        obtain ⟨hs₃, e₃, hri, cod, hcod, hrk⟩ := mkApp_rel hs₂ (e₂.tm _ rf.1) ra.1 hx₃
        have e₁₃ := (e₁.trans e₂).trans e₃
        have hcodi : tyImage s₂ cod := by
          have := hs₂.tyOk _ (typeOf_image hs₂ (e₂.tm _ rf.1))
          rw [hcod] at this
          exact this.2 cod (by simp)
        have hce : eraseTy tty = eraseTy cod := by
          have h₁ := eraseTy_arrow_kind hcod
          rw [rf.2.1, ra.2.1, htyeq] at h₁
          exact (arrowAt_inj h₁).2.2
        have hcod' : tty = cod :=
          eraseTy_inj hs₂ ((e₁.trans e₂).ty _ hn.2.2) hcodi hce
        subst hcod'
        refine close_finish hs₃ e₁₃ (ho₂.mono e₃ (mkApp_cache hx₃)) ht.1
          ⟨hri, typeOf_app hrk, ?_⟩
        rw [eraseTm_kind hrk, eraseTKind, rf.2.2, ra.2.2]
        simp [eraseTm, eraseTKind, closeFv]
      | abs bty body tty =>
        unfold closeAt at h
        simp only [bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure, modify,
          modifyGet, MonadStateOf.modifyGet, Term.id] at h
        rw [hg] at h
        dsimp only at h
        have hsz' : sizeOf (Term.mk i (.abs bty body tty)) =
            1 + sizeOf i + (1 + sizeOf bty + sizeOf body + sizeOf tty) := by simp
        obtain ⟨hbty, htyi, hbody, htye⟩ := tmIn_abs hs ht rfl
        obtain ⟨body', s₁, hx₁, h₁⟩ := ebind_ok h
        obtain ⟨hs₁, e₁, ho₁, rb⟩ :=
          ih body (by omega) (k + 1) s s₁ body' (eraseTy bty :: Γ) hs hty hbody ho hx₁
        obtain ⟨r₀, s₂, hx₂, hrec⟩ := ebind_ok h₁
        obtain ⟨hq₁, hq₂⟩ := close_record_ok hrec
        subst hq₁ hq₂
        obtain ⟨hs₂, e₂, hri, ty', hty', hrk⟩ := mkAbs_rel hs₁ (e₁.ty _ hbty) rb.1 hx₂
        have hty'i : tyImage s₂ ty' := by
          have := hs₂.tmOk _ hri
          rw [hrk] at this
          exact this.2.2
        have hte : eraseTy tty = eraseTy ty' := by
          rw [htye, eraseTy_arrow_kind hty', rb.2.1]
        have htt : tty = ty' := eraseTy_inj hs₂ ((e₁.trans e₂).ty _ htyi) hty'i hte
        subst htt
        refine close_finish hs₂ (e₁.trans e₂) (ho₁.mono e₂ (mkAbs_cache hx₂)) ht.1
          ⟨hri, typeOf_abs hrk, ?_⟩
        rw [eraseTm_kind hrk, eraseTKind, rb.2.2]
        simp [eraseTm, eraseTKind, closeFv]

end PanZk.HolMeta
