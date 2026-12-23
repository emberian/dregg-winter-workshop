import PanZk.HolMeta.Rules

/-!
`betaConv`: the checker's memoized substitution `instAt` computes
`termSubst` on erased terms, so the theorem `ruleBeta` returns is an instance
of the beta rule.
-/

namespace PanZk.HolMeta

open PanZk.OpenTheory

theorem ebind_ok {α β : Type} {x : M α} {f : α → M β} {s s' : Store} {b : β}
    (h : EStateM.bind x f s = .ok b s') : ∃ a s₁, x s = .ok a s₁ ∧ f a s₁ = .ok b s' := by
  simp only [EStateM.bind] at h
  split at h
  · rename_i a s₁ hx
    exact ⟨a, s₁, hx, h⟩
  · cases h

/-- The four memo tables are unchanged. -/
structure SameCache (s s' : Store) : Prop where
  ty : s'.tyCache = s.tyCache
  tm : s'.tmCache = s.tmCache
  close : s'.closeCache = s.closeCache
  inst : s'.instCache = s.instCache

theorem SameCache.refl (s : Store) : SameCache s s := ⟨rfl, rfl, rfl, rfl⟩

theorem SameCache.trans {a b c : Store} (h₁ : SameCache a b) (h₂ : SameCache b c) :
    SameCache a c :=
  ⟨h₂.ty.trans h₁.ty, h₂.tm.trans h₁.tm, h₂.close.trans h₁.close, h₂.inst.trans h₁.inst⟩

theorem internTy_cache {s s' : Store} {kind : TyKind} {r : HolType}
    (h : internTy kind s = .ok r s') : SameCache s s' := by
  rw [internTy_step] at h
  split at h <;> cases h
  · exact SameCache.refl s
  · exact ⟨rfl, rfl, rfl, rfl⟩

theorem internTm_cache {s s' : Store} {kind : TKind} {r : Term}
    (h : internTm kind s = .ok r s') : SameCache s s' := by
  rw [internTm_step] at h
  split at h <;> cases h
  · exact SameCache.refl s
  · exact ⟨rfl, rfl, rfl, rfl⟩

theorem mkApp_cache {s s' : Store} {f a r : Term} (h : mkApp f a s = .ok r s') :
    SameCache s s' := by
  unfold mkApp at h
  split at h
  · split at h
    · cases h
    · split at h
      · cases h
      · exact internTm_cache h
  · cases h

theorem mkAbs_cache {s s' : Store} {bty : HolType} {body r : Term}
    (h : mkAbs bty body s = .ok r s') : SameCache s s' := by
  unfold mkAbs at h
  split at h
  · rename_i ty s₁ harr
    exact (internTy_cache harr).trans (internTm_cache h)
  · cases h

/-!
## `instAt`
-/

/-- `r` is `t` with `arg` substituted for index `k`. -/
def InstRel (arg : Term) (s : Store) (k : Nat) (t r : Term) : Prop :=
  tmImage s r ∧ r.typeOf = t.typeOf ∧
    eraseTm r = termSubst k (eraseTm arg) (eraseTm t)

/-- Every entry of the substitution memo table is correct. -/
def InstCacheOk (arg : Term) (s : Store) : Prop :=
  ∀ k id r, s.instCache.get? ⟨k, id⟩ = some r →
    ∃ t, tmImage s t ∧ t.id = id ∧ InstRel arg s k t r

theorem InstRel.mono {arg : Term} {s s' : Store} {k : Nat} {t r : Term} (h : Ext s s')
    (hr : InstRel arg s k t r) : InstRel arg s' k t r :=
  ⟨h.tm _ hr.1, hr.2⟩

theorem InstCacheOk.mono {arg : Term} {s s' : Store} (h : Ext s s') (hc : SameCache s s')
    (ho : InstCacheOk arg s) : InstCacheOk arg s' := by
  intro k id r hg
  rw [hc.inst] at hg
  obtain ⟨t, ht, hid, hr⟩ := ho k id r hg
  exact ⟨t, h.tm _ ht, hid, hr.mono h⟩

/-- Recording a correct result keeps the store and the table correct. -/
theorem inst_record {arg : Term} {s : Store} {k : Nat} {t r : Term} (hs : StoreOk s)
    (ho : InstCacheOk arg s) (ht : tmImage s t) (hr : InstRel arg s k t r) :
    let s' : Store := { s with instCache := s.instCache.insert ⟨k, t.id⟩ r }
    StoreOk s' ∧ Ext s s' ∧ InstCacheOk arg s' ∧ InstRel arg s' k t r := by
  intro s'
  have hext : Ext s s' := ⟨fun _ h => h, fun _ h => h, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨⟨⟨hs.inv.tmLt, hs.inv.tmKeyOk, hs.inv.tmUniq, hs.inv.tyLt, hs.inv.tyKeyOk,
    hs.inv.tyUniq⟩, hs.tmOk, hs.tyOk⟩, hext, ?_, hr⟩
  intro k' id r' hg
  simp only [s'] at hg
  rw [Std.HashMap.get?_insert] at hg
  split at hg
  · rename_i hkey
    have hkey' : (⟨k, t.id⟩ : InstKey) = ⟨k', id⟩ := eq_of_beq hkey
    cases hg
    simp only [InstKey.mk.injEq] at hkey'
    obtain ⟨rfl, rfl⟩ := hkey'
    exact ⟨t, ht, rfl, hr⟩
  · obtain ⟨t', ht', hid, hr'⟩ := ho k' id r' hg
    exact ⟨t', ht', hid, hr'⟩

theorem inst_hit {arg : Term} {s : Store} {k : Nat} {t r : Term} (hs : StoreOk s)
    (ho : InstCacheOk arg s) (ht : tmImage s t)
    (hg : s.instCache.get? ⟨k, t.id⟩ = some r) : InstRel arg s k t r := by
  obtain ⟨t', ht', hid, hr⟩ := ho k t.id r hg
  rw [hs.inv.tmUniq t' t ht' ht hid] at hr
  exact hr

theorem tmIn_abs {s : Store} {Γ : List HolType} {t body : Term} {bty ty : HolType}
    (hs : StoreOk s) (ht : TmIn s Γ t) (hk : t.kind = .abs bty body ty) :
    tyImage s bty ∧ tyImage s ty ∧ TmIn s (eraseTy bty :: Γ) body ∧
      eraseTy ty = arrowAt 0 (eraseTy bty) (eraseTy body.typeOf) := by
  have hn := hs.tmOk t ht.1
  rw [hk] at hn
  obtain ⟨w⟩ := ht.2
  rw [eraseTm_kind hk, eraseTKind, typeOf_abs hk] at w
  have hid := eraseTy_id ty
  generalize eraseTy ty = e at w hid ⊢
  cases w with
  | abs _ _ _ cod iArr _ wb =>
    have hc := wt_erase_typeOf wb
    subst hc
    simp only [arrowAt, HolType.id] at hid
    subst hid
    exact ⟨hn.1, hn.2.2, ⟨hn.2.1, ⟨wb⟩⟩, rfl⟩

theorem tmIn_bvar {s : Store} {Γ : List HolType} {t : Term} {j : Nat} {ty : HolType}
    (ht : TmIn s Γ t) (hk : t.kind = .bvar j ty) : Γ[j]? = some (eraseTy ty) := by
  obtain ⟨w⟩ := ht.2
  rw [eraseTm_kind hk, eraseTKind, typeOf_bvar hk] at w
  cases w with
  | bvar _ _ _ _ h => exact h

theorem tmIn_app_ty {s : Store} {Γ : List HolType} {t f a : Term} {ty : HolType}
    (ht : TmIn s Γ t) (hk : t.kind = .app f a ty) :
    eraseTy f.typeOf = arrowAt 0 (eraseTy a.typeOf) (eraseTy ty) := by
  obtain ⟨w⟩ := ht.2
  rw [eraseTm_kind hk, eraseTKind, typeOf_app hk] at w
  cases w with
  | app _ _ _ dom _ iArr _ wf wa =>
    have h₁ := wt_erase_typeOf wf
    have h₂ := wt_erase_typeOf wa
    subst h₂
    have hid := eraseTy_id f.typeOf
    rw [← h₁] at hid
    simp only [arrowAt, HolType.id] at hid
    subst hid
    exact h₁.symm

theorem pure_ok {α : Type} {a b : α} {s s' : Store}
    (h : (EStateM.pure a : M α) s = .ok b s') : a = b ∧ s = s' := by
  simp only [EStateM.pure] at h
  cases h
  exact ⟨rfl, rfl⟩

theorem inst_record_ok {k i : Nat} {r r₀ : Term} {s₁ s' : Store}
    (h : ((EStateM.modifyGet fun s : Store =>
        (PUnit.unit, { s with instCache := s.instCache.insert ⟨k, i⟩ r₀ })).bind
      fun _ => (EStateM.pure r₀ : M Term)) s₁ = .ok r s') :
    r₀ = r ∧ s' = { s₁ with instCache := s₁.instCache.insert ⟨k, i⟩ r₀ } := by
  simp only [EStateM.bind, EStateM.modifyGet, EStateM.pure] at h
  cases h
  exact ⟨rfl, rfl⟩

theorem inst_finish {arg : Term} {s s₁ : Store} {k : Nat} {t r : Term}
    (hs₁ : StoreOk s₁) (e : Ext s s₁) (ho₁ : InstCacheOk arg s₁) (ht : tmImage s t)
    (hr : InstRel arg s₁ k t r) :
    let s' : Store := { s₁ with instCache := s₁.instCache.insert ⟨k, t.id⟩ r }
    StoreOk s' ∧ Ext s s' ∧ InstCacheOk arg s' ∧ InstRel arg s' k t r := by
  intro s'
  obtain ⟨a, b, c, d⟩ := inst_record hs₁ ho₁ (e.tm _ ht) hr
  exact ⟨a, e.trans b, c, d⟩

theorem instAt_rel (arg : Term) : ∀ (n : Nat) (t : Term), sizeOf t ≤ n →
    ∀ (k : Nat) (s s' : Store) (r : Term) (Γi Γo : List HolType),
    StoreOk s → tmImage s arg → TmIn s (Γi ++ eraseTy arg.typeOf :: Γo) t → Γi.length = k →
    InstCacheOk arg s → instAt k arg t s = .ok r s' →
    StoreOk s' ∧ Ext s s' ∧ InstCacheOk arg s' ∧ InstRel arg s' k t r := by
  intro n
  induction n with
  | zero =>
    intro t hsz
    cases t
    simp at hsz
  | succ n ih =>
    intro t hsz k s s' r Γi Γo hs harg ht hk ho h
    obtain ⟨i, kind⟩ := t
    have hn := hs.tmOk _ ht.1
    cases kind with
      | bvar j ty =>
        unfold instAt at h
        simp only [bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure, modify,
          modifyGet, MonadStateOf.modifyGet] at h
        have hget := tmIn_bvar ht rfl
        by_cases hjk : (j == k) = true
        · rw [ite_eq_left hjk] at h
          obtain ⟨hp₁, hp₂⟩ := pure_ok h
          subst hp₁ hp₂
          have hjk' : j = k := by simpa using hjk
          have hty : eraseTy ty = eraseTy arg.typeOf :=
            get_length_eq Γi _ Γo (hjk'.trans hk.symm) hget
          have hty' : ty = arg.typeOf := eraseTy_inj hs hn (typeOf_image hs harg) hty
          exact ⟨hs, Ext.refl s, ho, harg, hty'.symm, by simp [eraseTm, eraseTKind, termSubst, hjk']⟩
        · rw [ite_eq_right hjk] at h
          have hjk' : j ≠ k := by simpa using hjk
          by_cases hgt : j > k
          · rw [ite_eq_left hgt] at h
            obtain ⟨hs₁, e₁, hri, hrk⟩ := internTm_rel hs (kind := .bvar (j - 1) ty) hn h
            refine ⟨hs₁, e₁, ho.mono e₁ (internTm_cache h), hri, typeOf_bvar hrk, ?_⟩
            rw [eraseTm_kind hrk]
            simp [eraseTm, eraseTKind, termSubst, hjk', hgt]
          · rw [ite_eq_right hgt] at h
            obtain ⟨hp₁, hp₂⟩ := pure_ok h
            subst hp₁ hp₂
            exact ⟨hs, Ext.refl s, ho, ht.1, rfl, by simp [eraseTm, eraseTKind, termSubst, hjk', hgt]⟩
      | fvar name ty =>
        unfold instAt at h
        simp only [bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure, modify,
          modifyGet, MonadStateOf.modifyGet] at h
        obtain ⟨hp₁, hp₂⟩ := pure_ok h
        subst hp₁ hp₂
        exact ⟨hs, Ext.refl s, ho, ht.1, rfl, by simp [eraseTm, eraseTKind, termSubst]⟩
      | const name prov ty =>
        unfold instAt at h
        simp only [bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure, modify,
          modifyGet, MonadStateOf.modifyGet] at h
        obtain ⟨hp₁, hp₂⟩ := pure_ok h
        subst hp₁ hp₂
        exact ⟨hs, Ext.refl s, ho, ht.1, rfl, by simp [eraseTm, eraseTKind, termSubst]⟩
      | app f a ty =>
        unfold instAt at h
        simp only [bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure, modify,
          modifyGet, MonadStateOf.modifyGet] at h
        cases hg : s.instCache.get? ⟨k, i⟩ with
        | some r' =>
          rw [hg] at h
          obtain ⟨hp₁, hp₂⟩ := pure_ok h
          subst hp₁ hp₂
          exact ⟨hs, Ext.refl s, ho, inst_hit hs ho ht.1 hg⟩
        | none =>
          rw [hg] at h
          dsimp only at h
          have hsz' : sizeOf (Term.mk i (.app f a ty)) =
              1 + sizeOf i + (1 + sizeOf f + sizeOf a + sizeOf ty) := by simp
          obtain ⟨hf, ha⟩ := tmIn_app hs ht rfl
          have htyeq := tmIn_app_ty ht rfl
          obtain ⟨f', s₁, hx₁, h₁⟩ := ebind_ok h
          obtain ⟨hs₁, e₁, ho₁, rf⟩ :=
            ih f (by omega) k s s₁ f' Γi Γo hs harg hf hk ho hx₁
          obtain ⟨a', s₂, hx₂, h₂⟩ := ebind_ok h₁
          obtain ⟨hs₂, e₂, ho₂, ra⟩ :=
            ih a (by omega) k s₁ s₂ a' Γi Γo hs₁ (e₁.tm _ harg) (ha.mono e₁) hk ho₁ hx₂
          by_cases hsame : (f'.id == f.id && a'.id == a.id) = true
          · rw [ite_eq_left hsame] at h₂
            obtain ⟨r₀, s₃, hx₃, hrec⟩ := ebind_ok h₂
            obtain ⟨hp₁, hp₂⟩ := pure_ok hx₃
            subst hp₁ hp₂
            obtain ⟨hq₁, hq₂⟩ := inst_record_ok hrec
            subst hq₁ hq₂
            simp only [Bool.and_eq_true, beq_iff_eq] at hsame
            have e₁₂ := e₁.trans e₂
            have hff := hs₂.inv.tmUniq _ _ (e₂.tm _ rf.1) (e₁₂.tm _ hf.1) hsame.1
            have haa := hs₂.inv.tmUniq _ _ ra.1 (e₁₂.tm _ ha.1) hsame.2
            refine inst_finish hs₂ e₁₂ ho₂ ht.1 ⟨e₁₂.tm _ ht.1, rfl, ?_⟩
            have g₁ := rf.2.2
            have g₂ := ra.2.2
            rw [hff] at g₁
            rw [haa] at g₂
            simp only [eraseTm, eraseTKind, termSubst]
            rw [← g₁, ← g₂]
          rw [ite_eq_right hsame] at h₂
          obtain ⟨r₀, s₃, hx₃, hrec⟩ := ebind_ok h₂
          obtain ⟨hq₁, hq₂⟩ := inst_record_ok hrec
          subst hq₁ hq₂
          obtain ⟨hs₃, e₃, hri, cod, hcod, hrk⟩ := mkApp_rel hs₂ (e₂.tm _ rf.1) ra.1 hx₃
          have e₁₃ := (e₁.trans e₂).trans e₃
          have hcodi : tyImage s₂ cod := by
            have := hs₂.tyOk _ (typeOf_image hs₂ (e₂.tm _ rf.1))
            rw [hcod] at this
            exact this.2 cod (by simp)
          have hce : eraseTy ty = eraseTy cod := by
            have h₁ := eraseTy_arrow_kind hcod
            rw [rf.2.1, ra.2.1, htyeq] at h₁
            exact (arrowAt_inj h₁).2.2
          have hcod' : ty = cod :=
            eraseTy_inj hs₂ ((e₁.trans e₂).ty _ hn.2.2) hcodi hce
          subst hcod'
          refine inst_finish hs₃ e₁₃ ((ho₂.mono e₃ (mkApp_cache hx₃))) ht.1
            ⟨hri, typeOf_app hrk, ?_⟩
          rw [eraseTm_kind hrk, eraseTKind, rf.2.2, ra.2.2]
          simp [eraseTm, eraseTKind, termSubst]
      | abs bty body ty =>
        unfold instAt at h
        simp only [bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure, modify,
          modifyGet, MonadStateOf.modifyGet] at h
        cases hg : s.instCache.get? ⟨k, i⟩ with
        | some r' =>
          rw [hg] at h
          obtain ⟨hp₁, hp₂⟩ := pure_ok h
          subst hp₁ hp₂
          exact ⟨hs, Ext.refl s, ho, inst_hit hs ho ht.1 hg⟩
        | none =>
          rw [hg] at h
          dsimp only at h
          have hsz' : sizeOf (Term.mk i (.abs bty body ty)) =
              1 + sizeOf i + (1 + sizeOf bty + sizeOf body + sizeOf ty) := by simp
          obtain ⟨hbty, htyi, hbody, htye⟩ := tmIn_abs hs ht rfl
          obtain ⟨body', s₁, hx₁, h₁⟩ := ebind_ok h
          obtain ⟨hs₁, e₁, ho₁, rb⟩ :=
            ih body (by omega) (k + 1) s s₁ body' (eraseTy bty :: Γi) Γo hs harg hbody
              (by simp [hk]) ho hx₁
          by_cases hsame : (body'.id == body.id) = true
          · rw [ite_eq_left hsame] at h₁
            obtain ⟨r₀, s₂, hx₂, hrec⟩ := ebind_ok h₁
            obtain ⟨hp₁, hp₂⟩ := pure_ok hx₂
            subst hp₁ hp₂
            obtain ⟨hq₁, hq₂⟩ := inst_record_ok hrec
            subst hq₁ hq₂
            have hbb := hs₁.inv.tmUniq _ _ rb.1 (e₁.tm _ hbody.1) (by simpa using hsame)
            refine inst_finish hs₁ e₁ ho₁ ht.1 ⟨e₁.tm _ ht.1, rfl, ?_⟩
            have g₁ := rb.2.2
            rw [hbb] at g₁
            simp only [eraseTm, eraseTKind, termSubst]
            rw [← g₁]
          rw [ite_eq_right hsame] at h₁
          obtain ⟨r₀, s₂, hx₂, hrec⟩ := ebind_ok h₁
          obtain ⟨hq₁, hq₂⟩ := inst_record_ok hrec
          subst hq₁ hq₂
          obtain ⟨hs₂, e₂, hri, ty', hty', hrk⟩ := mkAbs_rel hs₁ (e₁.ty _ hbty) rb.1 hx₂
          have hty'i : tyImage s₂ ty' := by
            have := hs₂.tmOk _ hri
            rw [hrk] at this
            exact this.2.2
          have hte : eraseTy ty = eraseTy ty' := by
            rw [htye, eraseTy_arrow_kind hty', rb.2.1]
          have htt : ty = ty' := eraseTy_inj hs₂ ((e₁.trans e₂).ty _ htyi) hty'i hte
          subst htt
          refine inst_finish hs₂ (e₁.trans e₂) (ho₁.mono e₂ (mkAbs_cache hx₂)) ht.1
            ⟨hri, typeOf_abs hrk, ?_⟩
          rw [eraseTm_kind hrk, eraseTKind, rb.2.2]
          simp [eraseTm, eraseTKind, termSubst]

/-!
## `betaConv`
-/

theorem destAbs_rel {s s' : Store} {t body : Term} {bty : HolType}
    (h : destAbs t s = .ok (bty, body) s') : s' = s ∧ ∃ ty, t.kind = .abs bty body ty := by
  obtain ⟨i, kind⟩ := t
  unfold destAbs at h
  cases kind <;> simp only [Term.kind] at h
  case abs bty' body' ty =>
    obtain ⟨hp, hs⟩ := pure_ok h
    cases hp
    exact ⟨hs.symm, ty, rfl⟩
  all_goals cases h

theorem instTerm_rel {s s' : Store} {arg body r : Term} {Γo : List HolType}
    (hs : StoreOk s) (harg : tmImage s arg)
    (hb : TmIn s (eraseTy arg.typeOf :: Γo) body) (h : instTerm arg body s = .ok r s') :
    StoreOk s' ∧ Ext s s' ∧ InstRel arg s' 0 body r := by
  unfold instTerm at h
  simp only [bind, EStateM.bind, modify, modifyGet, MonadStateOf.modifyGet,
    EStateM.modifyGet] at h
  have hs₀ : StoreOk { s with instCache := ∅ } :=
    ⟨⟨hs.inv.tmLt, hs.inv.tmKeyOk, hs.inv.tmUniq, hs.inv.tyLt, hs.inv.tyKeyOk,
      hs.inv.tyUniq⟩, hs.tmOk, hs.tyOk⟩
  have e₀ : Ext s { s with instCache := ∅ } :=
    ⟨fun _ h => h, fun _ h => h, rfl, rfl, rfl, rfl, rfl⟩
  have ho : InstCacheOk arg { s with instCache := ∅ } := by
    intro k id r hg
    simp at hg
  obtain ⟨h₁, h₂, _, h₄⟩ := instAt_rel arg (sizeOf body) body (Nat.le_refl _) 0 _ s' r []
    Γo hs₀ harg hb rfl ho h
  exact ⟨h₁, e₀.trans h₂, h₄⟩

theorem ruleBeta_rel {s s' : Store} {t : Term} {th : Thm} (hs : StoreOk s)
    (ht : TmIn s [] t) (h : ruleBeta t s = .ok th s') :
    StoreOk s' ∧ Ext s s' ∧ ThmOk s' th := by
  unfold ruleBeta at h
  obtain ⟨⟨f, arg⟩, s₁, hd₁, k₁⟩ := bind_ok h
  clear h
  obtain ⟨hse, ty, hkt⟩ := destApp_rel hd₁
  subst hse
  dsimp only at k₁
  obtain ⟨⟨bty, body⟩, s₂, hd₂, k₂⟩ := bind_ok k₁
  clear k₁
  obtain ⟨hse, fty, hkf⟩ := destAbs_rel hd₂
  subst hse
  dsimp only at k₂
  obtain ⟨hf, ha⟩ := tmIn_app hs ht hkt
  have hfty := tmIn_app_ty ht hkt
  obtain ⟨hbtyi, hftyi, hbody, hftye⟩ := tmIn_abs hs hf hkf
  rw [typeOf_abs hkf, hftye] at hfty
  obtain ⟨_, hbe, hce⟩ := arrowAt_inj hfty
  obtain ⟨r, s₃, hi, k₃⟩ := bind_ok k₂
  clear k₂
  obtain ⟨hs₃, e₃, hri, hrty, hre⟩ := instTerm_rel hs ha.1 (hbe ▸ hbody) hi
  obtain ⟨eq, s₄, he, k₄⟩ := bind_ok k₃
  clear k₃
  obtain ⟨hs₄, e₄, hei, _, hee, _⟩ := mkEq_rel hs₃ (e₃.tm _ ht.1) hri he
  obtain ⟨hs₅, e₅, rfl⟩ := mkThm_rel hs₄ k₄
  refine ⟨hs₅, (e₃.trans e₄).trans e₅, thmOk_finish hs₅ (D := []) (fun _ hm => by cases hm)
    (e₅.tm _ hei) (fun _ ha => by cases ha) (fun _ hd => by cases hd) ?_
    (fun _ he => by cases he) (fun _ hm => by cases hm) (fun _ hd => by cases hd)⟩
  obtain ⟨wb⟩ := hbody.2
  obtain ⟨wa⟩ := ha.2
  rw [← hbe] at wa
  have hd := Deriv.beta (axs := thAxs [] []) _ _ _ _ ⟨wb⟩ ⟨wa⟩
  rw [hee, hre, typeOf_app hkt, ← hce]
  have hte : eraseTm t = mkAppT (mkAbsT (eraseTy bty) (eraseTm body) (eraseTy body.typeOf))
      (eraseTm arg) (eraseTy body.typeOf) := by
    rw [eraseTm_kind hkt, eraseTKind, eraseTm_kind hkf, eraseTKind, hftye, ← hce]
    rfl
  rw [hte]
  exact hd

end PanZk.HolMeta
