import Std.Data.HashSet.Lemmas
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
  ∀ k id r, s.closeCache.get? ⟨k, id⟩ = some r →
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
    (hg : s.closeCache.get? ⟨k, t.id⟩ = some r) : CloseRel name ty s k t r := by
  obtain ⟨t', ht', hid, hr⟩ := ho k t.id r hg
  rw [hs.inv.tmUniq t' t ht' ht hid] at hr
  exact hr

theorem close_record_ok {key : InstKey} {r r₀ : Term} {s₁ s' : Store}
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
    let s' : Store := { s₁ with closeCache := s₁.closeCache.insert ⟨k, t.id⟩ r }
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
    have hkey' : (⟨k, t.id⟩ : InstKey) = ⟨k', id⟩ := eq_of_beq hkey
    cases hg
    simp only [InstKey.mk.injEq] at hkey'
    obtain ⟨rfl, rfl⟩ := hkey'
    exact ⟨t, e.tm _ ht, rfl, hr⟩
  · exact ho₁ k' id r' hg

/-- On interned types the checker's variable test is the erased one. -/
theorem close_test {s : Store} (hs : StoreOk s) {n name : OTName} {tty ty : HolType}
    (h₁ : tyImage s tty) (h₂ : tyImage s ty) :
    (tty.id == ty.id && n == name) = true ↔ (n = name ∧ eraseTy tty = eraseTy ty) := by
  simp only [Bool.and_eq_true, beq_iff_eq]
  constructor
  · intro h
    exact ⟨h.2, by rw [hs.inv.tyUniq _ _ h₁ h₂ h.1]⟩
  · intro h
    exact ⟨by rw [eraseTy_inj hs h₁ h₂ h.2], h.1⟩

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
    cases kind with
      | fvar m tty =>
        unfold closeAt at h
        simp only [bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure, modify,
          modifyGet, MonadStateOf.modifyGet] at h
        have htest := close_test (n := m) (name := name) hs hn hty
        by_cases hc : (tty.id == ty.id && m == name) = true
        · rw [ite_eq_left hc] at h
          obtain ⟨hs₁, e₁, hri, hrk⟩ := internTm_rel hs (kind := .bvar k ty) hty h
          have hc' : tty.id = ty.id ∧ m = name := by simpa using hc
          have htt : tty = ty := hs.inv.tyUniq _ _ hn hty hc'.1
          refine ⟨hs₁, e₁, ho.mono e₁ (internTm_cache h), hri, (typeOf_bvar hrk).trans htt.symm, ?_⟩
          rw [eraseTm_kind hrk]
          simp [eraseTm, eraseTKind, closeFv, htest.mp hc]
        · rw [ite_eq_right hc] at h
          obtain ⟨hp₁, hp₂⟩ := pure_ok h
          subst hp₁ hp₂
          have hne : ¬ (m = name ∧ eraseTy tty = eraseTy ty) := fun h' => hc (htest.mpr h')
          exact ⟨hs, Ext.refl s, ho, ht.1, rfl, by simp [eraseTm, eraseTKind, closeFv, hne]⟩
      | bvar j tty =>
        unfold closeAt at h
        simp only [bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure, modify,
          modifyGet, MonadStateOf.modifyGet] at h
        obtain ⟨hp₁, hp₂⟩ := pure_ok h
        subst hp₁ hp₂
        exact ⟨hs, Ext.refl s, ho, ht.1, rfl, by simp [eraseTm, eraseTKind, closeFv]⟩
      | const m prov tty =>
        unfold closeAt at h
        simp only [bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure, modify,
          modifyGet, MonadStateOf.modifyGet] at h
        obtain ⟨hp₁, hp₂⟩ := pure_ok h
        subst hp₁ hp₂
        exact ⟨hs, Ext.refl s, ho, ht.1, rfl, by simp [eraseTm, eraseTKind, closeFv]⟩
      | app f a tty =>
        unfold closeAt at h
        simp only [bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure, modify,
          modifyGet, MonadStateOf.modifyGet] at h
        cases hg : s.closeCache.get? ⟨k, i⟩ with
        | some r' =>
          rw [hg] at h
          obtain ⟨hp₁, hp₂⟩ := pure_ok h
          subst hp₁ hp₂
          exact ⟨hs, Ext.refl s, ho, close_hit hs ho ht.1 hg⟩
        | none =>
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
          by_cases hsame : (f'.id == f.id && a'.id == a.id) = true
          · rw [ite_eq_left hsame] at h₂
            obtain ⟨r₀, s₃, hx₃, hrec⟩ := ebind_ok h₂
            obtain ⟨hp₁, hp₂⟩ := pure_ok hx₃
            subst hp₁ hp₂
            obtain ⟨hq₁, hq₂⟩ := close_record_ok hrec
            subst hq₁ hq₂
            simp only [Bool.and_eq_true, beq_iff_eq] at hsame
            have e₁₂ := e₁.trans e₂
            have hff := hs₂.inv.tmUniq _ _ (e₂.tm _ rf.1) (e₁₂.tm _ hf.1) hsame.1
            have haa := hs₂.inv.tmUniq _ _ ra.1 (e₁₂.tm _ ha.1) hsame.2
            refine close_finish hs₂ e₁₂ ho₂ ht.1 ⟨e₁₂.tm _ ht.1, rfl, ?_⟩
            have g₁ := rf.2.2
            have g₂ := ra.2.2
            rw [hff] at g₁
            rw [haa] at g₂
            simp only [eraseTm, eraseTKind, closeFv]
            rw [← g₁, ← g₂]
          rw [ite_eq_right hsame] at h₂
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
          modifyGet, MonadStateOf.modifyGet] at h
        cases hg : s.closeCache.get? ⟨k, i⟩ with
        | some r' =>
          rw [hg] at h
          obtain ⟨hp₁, hp₂⟩ := pure_ok h
          subst hp₁ hp₂
          exact ⟨hs, Ext.refl s, ho, close_hit hs ho ht.1 hg⟩
        | none =>
          rw [hg] at h
          dsimp only at h
          have hsz' : sizeOf (Term.mk i (.abs bty body tty)) =
              1 + sizeOf i + (1 + sizeOf bty + sizeOf body + sizeOf tty) := by simp
          obtain ⟨hbty, htyi, hbody, htye⟩ := tmIn_abs hs ht rfl
          obtain ⟨body', s₁, hx₁, h₁⟩ := ebind_ok h
          obtain ⟨hs₁, e₁, ho₁, rb⟩ :=
            ih body (by omega) (k + 1) s s₁ body' (eraseTy bty :: Γ) hs hty hbody ho hx₁
          by_cases hsame : (body'.id == body.id) = true
          · rw [ite_eq_left hsame] at h₁
            obtain ⟨r₀, s₂, hx₂, hrec⟩ := ebind_ok h₁
            obtain ⟨hp₁, hp₂⟩ := pure_ok hx₂
            subst hp₁ hp₂
            obtain ⟨hq₁, hq₂⟩ := close_record_ok hrec
            subst hq₁ hq₂
            have hbb := hs₁.inv.tmUniq _ _ rb.1 (e₁.tm _ hbody.1) (by simpa using hsame)
            refine close_finish hs₁ e₁ ho₁ ht.1 ⟨e₁.tm _ ht.1, rfl, ?_⟩
            have g₁ := rb.2.2
            rw [hbb] at g₁
            simp only [eraseTm, eraseTKind, closeFv]
            rw [← g₁]
          rw [ite_eq_right hsame] at h₁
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

theorem closeTerm_rel {s s' : Store} {name : OTName} {ty : HolType} {body r : Term}
    {Γ : List HolType} (hs : StoreOk s) (hty : tyImage s ty) (hb : TmIn s Γ body)
    (h : closeTerm name ty body s = .ok r s') :
    StoreOk s' ∧ Ext s s' ∧ CloseRel name ty s' 0 body r := by
  unfold closeTerm at h
  simp only [bind, EStateM.bind, modify, modifyGet, MonadStateOf.modifyGet,
    EStateM.modifyGet] at h
  have hs₀ : StoreOk { s with closeCache := ∅ } :=
    ⟨⟨hs.inv.tmLt, hs.inv.tmKeyOk, hs.inv.tmUniq, hs.inv.tyLt, hs.inv.tyKeyOk,
      hs.inv.tyUniq⟩, hs.tmOk, hs.tyOk⟩
  have e₀ : Ext s { s with closeCache := ∅ } :=
    ⟨fun _ h => h, fun _ h => h, rfl, rfl, rfl, rfl, rfl⟩
  have ho : CloseCacheOk name ty { s with closeCache := ∅ } := by
    intro k id r hg
    simp at hg
  obtain ⟨h₁, h₂, _, h₄⟩ := closeAt_rel name ty (sizeOf body) body (Nat.le_refl _) 0 _ s' r
    Γ hs₀ hty hb ho h
  exact ⟨h₁, e₀.trans h₂, h₄⟩

/-- `mkAbsVar` binds the variable: the result erases to the abstraction of the
closed body, and it is closed and well typed when the body is. -/
theorem mkAbsVar_rel {s s' : Store} {name : OTName} {ty : HolType} {body r : Term}
    (hs : StoreOk s) (hty : tyImage s ty) (hb : TmIn s [] body)
    (h : mkAbsVar name ty body s = .ok r s') :
    StoreOk s' ∧ Ext s s' ∧ TmIn s' [] r ∧
      eraseTm r = mkAbsT (eraseTy ty) (closeFv 0 name (eraseTy ty) (eraseTm body))
        (eraseTy body.typeOf) ∧
      eraseTy r.typeOf = arrowAt 0 (eraseTy ty) (eraseTy body.typeOf) := by
  unfold mkAbsVar at h
  obtain ⟨c, s₁, hc, k⟩ := bind_ok h
  obtain ⟨hs₁, e₁, hci, hcty, hce⟩ := closeTerm_rel hs hty hb hc
  obtain ⟨hs₂, e₂, hri, aty, haty, hrk⟩ := mkAbs_rel hs₁ (e₁.ty _ hty) hci k
  rw [hcty] at haty
  have hre : eraseTm r = mkAbsT (eraseTy ty) (closeFv 0 name (eraseTy ty) (eraseTm body))
      (eraseTy body.typeOf) := by
    rw [eraseTm_kind hrk, eraseTKind, hce, eraseTy_arrow_kind haty]
    rfl
  have hrt : eraseTy r.typeOf = arrowAt 0 (eraseTy ty) (eraseTy body.typeOf) := by
    rw [typeOf_abs hrk, eraseTy_arrow_kind haty]
  refine ⟨hs₂, e₁.trans e₂, ⟨hri, ?_⟩, hre, hrt⟩
  obtain ⟨w⟩ := hb.2
  rw [hre, hrt]
  exact ⟨Wt.abs [] _ _ _ 0 0 (closeWt name (eraseTy ty) w)⟩

/-!
## `collectFree`
-/

/-- Every free variable of the term is in `acc`, by name and type identifier. -/
def FvIn (acc : Std.HashSet TmVarKey) (t : Term) : Prop :=
  leafAll (fun _ _ _ => True) (fun n ty => acc.contains ⟨n, ty.id⟩ = true) (fun _ => True) t

theorem FvIn.mono {acc acc' : Std.HashSet TmVarKey}
    (h : ∀ x, acc.contains x = true → acc'.contains x = true) {t : Term}
    (ht : FvIn acc t) : FvIn acc' t :=
  leafAll_mono (fun _ _ _ h => h) (fun _ _ hx => h _ hx) (fun _ h => h) t ht

/-- A visited identifier belongs to a term that is still being traversed, or
to one whose free variables are all collected. -/
def GoInv (s : Store) (seen : Std.HashSet Nat) (acc : Std.HashSet TmVarKey)
    (pend : List Term) : Prop :=
  ∀ u, tmImage s u → seen.contains u.id = true → u ∈ pend ∨ FvIn acc u

/-- Before the traversal no identifier is visited. -/
theorem goInv_empty (s : Store) : GoInv s ∅ ∅ [] := fun _ _ h => by simp at h

theorem collectFree_go {s : Store} (hs : StoreOk s) : ∀ (n : Nat) (t : Term), sizeOf t ≤ n →
    ∀ (seen : Std.HashSet Nat) (acc : Std.HashSet TmVarKey) (pend : List Term),
    tmImage s t → (∀ p, p ∈ pend → sizeOf t < sizeOf p) → GoInv s seen acc pend →
    GoInv s (collectFree.go t seen acc).1 (collectFree.go t seen acc).2 pend ∧
      FvIn (collectFree.go t seen acc).2 t ∧
      (∀ x, acc.contains x = true → (collectFree.go t seen acc).2.contains x = true) := by
  intro n
  induction n with
  | zero =>
    intro t hsz
    cases t
    simp at hsz
  | succ n ih =>
    intro t hsz seen acc pend ht hp hinv
    unfold collectFree.go
    by_cases hc : seen.contains t.id = true
    · rw [if_pos hc]
      refine ⟨hinv, ?_, fun _ h => h⟩
      cases hinv t ht hc with
      | inl h => exact absurd (hp t h) (Nat.lt_irrefl _)
      | inr h => exact h
    · rw [if_neg hc]
      have hn := hs.tmOk t ht
      have hseen : ∀ u, tmImage s u → (seen.insert t.id).contains u.id = true →
          u = t ∨ seen.contains u.id = true := by
        intro u hu hcu
        rw [Std.HashSet.contains_insert] at hcu
        cases hbeq : (t.id == u.id) with
        | true =>
          have hid : t.id = u.id := by simpa using hbeq
          exact Or.inl (hs.inv.tmUniq u t hu ht hid.symm)
        | false =>
          rw [hbeq] at hcu
          exact Or.inr (by simpa using hcu)
      obtain ⟨i, kind⟩ := t
      cases kind with
      | fvar m ty =>
        dsimp only
        refine ⟨?_, ?_, ?_⟩
        · intro u hu hcu
          cases hseen u hu hcu with
          | inl h =>
            subst h
            exact Or.inr (by simp [FvIn, leafAll])
          | inr h =>
            cases hinv u hu h with
            | inl h' => exact Or.inl h'
            | inr h' =>
              exact Or.inr (h'.mono fun x hx => by
                rw [Std.HashSet.contains_insert]
                simp [hx])
        · simp [FvIn, leafAll]
        · intro x hx
          rw [Std.HashSet.contains_insert]
          simp [hx]
      | bvar j ty =>
        dsimp only
        refine ⟨?_, trivial, fun _ h => h⟩
        intro u hu hcu
        cases hseen u hu hcu with
        | inl h =>
          subst h
          exact Or.inr trivial
        | inr h => exact hinv u hu h
      | const m prov ty =>
        dsimp only
        refine ⟨?_, trivial, fun _ h => h⟩
        intro u hu hcu
        cases hseen u hu hcu with
        | inl h =>
          subst h
          exact Or.inr trivial
        | inr h => exact hinv u hu h
      | app f a ty =>
        dsimp only
        have hsz' : sizeOf (Term.mk i (.app f a ty)) =
            1 + sizeOf i + (1 + sizeOf f + sizeOf a + sizeOf ty) := by simp
        have hinv₁ : GoInv s (seen.insert i) acc (Term.mk i (.app f a ty) :: pend) := by
          intro u hu hcu
          cases hseen u hu hcu with
          | inl h => exact Or.inl (h ▸ List.mem_cons_self)
          | inr h =>
            cases hinv u hu h with
            | inl h' => exact Or.inl (List.mem_cons_of_mem _ h')
            | inr h' => exact Or.inr h'
        have hpf : ∀ p, p ∈ Term.mk i (.app f a ty) :: pend → sizeOf f < sizeOf p := by
          intro p hp'
          cases hp' with
          | head => omega
          | tail _ h => have := hp p h; omega
        have hpa : ∀ p, p ∈ Term.mk i (.app f a ty) :: pend → sizeOf a < sizeOf p := by
          intro p hp'
          cases hp' with
          | head => omega
          | tail _ h => have := hp p h; omega
        obtain ⟨g₁, f₁, m₁⟩ := ih f (by omega) (seen.insert i) acc _ hn.1 hpf hinv₁
        obtain ⟨g₂, f₂, m₂⟩ := ih a (by omega) _ _ _ hn.2.1 hpa g₁
        refine ⟨?_, ⟨f₁.mono m₂, f₂⟩, fun x hx => m₂ x (m₁ x hx)⟩
        intro u hu hcu
        cases g₂ u hu hcu with
        | inl h =>
          cases h with
          | head => exact Or.inr ⟨f₁.mono m₂, f₂⟩
          | tail _ h => exact Or.inl h
        | inr h => exact Or.inr h
      | abs bty body ty =>
        dsimp only
        have hsz' : sizeOf (Term.mk i (.abs bty body ty)) =
            1 + sizeOf i + (1 + sizeOf bty + sizeOf body + sizeOf ty) := by simp
        have hinv₁ : GoInv s (seen.insert i) acc (Term.mk i (.abs bty body ty) :: pend) := by
          intro u hu hcu
          cases hseen u hu hcu with
          | inl h => exact Or.inl (h ▸ List.mem_cons_self)
          | inr h =>
            cases hinv u hu h with
            | inl h' => exact Or.inl (List.mem_cons_of_mem _ h')
            | inr h' => exact Or.inr h'
        have hpb : ∀ p, p ∈ Term.mk i (.abs bty body ty) :: pend → sizeOf body < sizeOf p := by
          intro p hp'
          cases hp' with
          | head => omega
          | tail _ h => have := hp p h; omega
        obtain ⟨g₁, f₁, m₁⟩ := ih body (by omega) (seen.insert i) acc _ hn.2.1 hpb hinv₁
        refine ⟨?_, ⟨trivial, f₁⟩, m₁⟩
        intro u hu hcu
        cases g₁ u hu hcu with
        | inl h =>
          cases h with
          | head => exact Or.inr ⟨trivial, f₁⟩
          | tail _ h => exact Or.inl h
        | inr h => exact Or.inr h

/-- `collectFree` returns every free variable of an interned term, and of every interned term whose
identifier its traversal visited. -/
theorem collectFree_visited {s : Store} (hs : StoreOk s) {t : Term} (ht : tmImage s t) :
    GoInv s (collectFree.go t ∅ ∅).1 (collectFree t) [] ∧ FvIn (collectFree t) t :=
  have h := collectFree_go hs (sizeOf t) t (Nat.le_refl _) ∅ ∅ [] ht (fun _ h => by cases h) (goInv_empty s)
  ⟨h.1, h.2.1⟩

/-- `collectFree` returns every free variable of an interned term. -/
theorem collectFree_complete {s : Store} (hs : StoreOk s) {t : Term} (ht : tmImage s t) :
    FvIn (collectFree t) t := (collectFree_visited hs ht).2

/-- A variable that `collectFree` does not report is not free in the erased
term. -/
theorem fvFree_of_fvIn {s : Store} (hs : StoreOk s) {acc : Std.HashSet TmVarKey}
    {vname : OTName} {vty : HolType} (hvty : tyImage s vty)
    (hnc : acc.contains ⟨vname, vty.id⟩ = false) : ∀ (n : Nat) (t : Term), sizeOf t ≤ n →
    tmImage s t → FvIn acc t → fvFree vname (eraseTy vty) (eraseTm t) := by
  intro n
  induction n with
  | zero =>
    intro t hsz
    cases t
    simp at hsz
  | succ n ih =>
    intro t hsz ht hf
    have hn := hs.tmOk t ht
    obtain ⟨i, kind⟩ := t
    cases kind with
    | fvar m ty =>
      simp only [eraseTm, eraseTKind, fvFree, leafAll]
      intro ⟨h₁, h₂⟩
      have hty : ty = vty := eraseTy_inj hs hn hvty h₂
      subst h₁ hty
      simp only [FvIn, leafAll] at hf
      rw [hf] at hnc
      cases hnc
    | bvar j ty => simp [eraseTm, eraseTKind, fvFree, leafAll]
    | const m prov ty => simp [eraseTm, eraseTKind, fvFree, leafAll]
    | app f a ty =>
      have hsz' : sizeOf (Term.mk i (.app f a ty)) =
          1 + sizeOf i + (1 + sizeOf f + sizeOf a + sizeOf ty) := by simp
      simp only [eraseTm, eraseTKind, fvFree, leafAll]
      exact ⟨ih f (by omega) hn.1 hf.1, ih a (by omega) hn.2.1 hf.2⟩
    | abs bty body ty =>
      have hsz' : sizeOf (Term.mk i (.abs bty body ty)) =
          1 + sizeOf i + (1 + sizeOf bty + sizeOf body + sizeOf ty) := by simp
      simp only [eraseTm, eraseTKind, fvFree, leafAll]
      exact ⟨trivial, ih body (by omega) hn.2.1 hf.2⟩

theorem get_ok {s s' a : Store} (h : (get : M Store) s = .ok a s') : s = a ∧ s = s' := by
  cases h
  exact ⟨rfl, rfl⟩

/-- A loop that only checks: it leaves the state alone and every element
passed. -/
theorem forIn_check {α : Type} (P : α → Prop) (f : α → PUnit → M (ForInStep PUnit))
    (s : Store)
    (hf : ∀ x r s', f x PUnit.unit s = .ok r s' → s' = s ∧ r = .yield PUnit.unit ∧ P x) :
    ∀ (xs : List α) (u : PUnit) (s' : Store), forIn xs PUnit.unit f s = .ok u s' →
      s' = s ∧ ∀ x, x ∈ xs → P x := by
  intro xs
  induction xs with
  | nil =>
    intro u s' h
    simp only [List.forIn_nil] at h
    obtain ⟨_, hs⟩ := pure_ok h
    exact ⟨hs.symm, fun _ hx => by cases hx⟩
  | cons x xs ih =>
    intro u s' h
    simp only [List.forIn_cons] at h
    obtain ⟨r, s₁, hx, k⟩ := bind_ok h
    obtain ⟨rfl, rfl, hp⟩ := hf x r s₁ hx
    dsimp only at k
    obtain ⟨hs, hrest⟩ := ih u s' k
    refine ⟨hs, ?_⟩
    intro y hy
    cases hy with
    | head => exact hp
    | tail _ hy => exact hrest y hy

theorem ruleAbs_rel {s s' : Store} {vname : OTName} {vty : HolType} {th₁ th : Thm}
    (hs : StoreOk s) (hn : Normal s) (hvty : tyImage s vty) (t₁ : ThmOk s th₁)
    (h : ruleAbs vname vty th₁ s = .ok th s') :
    StoreOk s' ∧ Ext s s' ∧ ThmOk s' th := by
  unfold ruleAbs at h
  obtain ⟨⟨l, r⟩, s₁, hd, k₁⟩ := bind_ok h
  clear h
  obtain ⟨⟨w₁⟩, hbh⟩ := thmOk_isBool t₁
  obtain ⟨hse, hl, hr, hlr, hsh⟩ := destEq_rel hs t₁.concl hn.2.2.1 w₁ hd
  have hse' := hse.symm
  subst hse'
  dsimp only at k₁
  obtain ⟨u, s₂, hloop, k₂⟩ := bind_ok k₁
  clear k₁
  obtain ⟨hse, hfree⟩ := forIn_check
    (fun h => (collectFree h).contains ⟨vname, vty.id⟩ = false) _ s (by
      intro x r s' hx
      obtain ⟨st, s₀, hget, k⟩ := bind_ok hx
      obtain ⟨hg₁, hg₂⟩ := get_ok hget
      rw [← hg₁, ← hg₂] at k
      by_cases hc : (!s.options.weakAbs && (collectFree x).contains ⟨vname, vty.id⟩) = true
      · rw [if_pos hc] at k
        obtain ⟨_, _, hthrow, _⟩ := bind_ok k
        cases hthrow
      · rw [if_neg hc] at k
        obtain ⟨hp, hs'⟩ := pure_ok k
        refine ⟨hs'.symm, hp.symm, ?_⟩
        simpa [hn.2.1] using hc) th₁.hyps u s₂ hloop
  have hse' := hse.symm
  subst hse'
  have hd₁ := t₁.deriv
  rw [hsh] at hd₁
  obtain ⟨_, ⟨wl⟩, ⟨wr⟩⟩ := wt_semEq_inv (hsh ▸ w₁)
  have hlin : TmIn s [] l := ⟨hl, ⟨wl⟩⟩
  have hrin : TmIn s [] r := ⟨hr, ⟨hlr ▸ wr⟩⟩
  obtain ⟨al, s₃, hal, k₃⟩ := bind_ok k₂
  clear k₂
  obtain ⟨hs₃, e₃, hali, hale, halt⟩ := mkAbsVar_rel hs hvty hlin hal
  obtain ⟨ar, s₄, har, k₄⟩ := bind_ok k₃
  clear k₃
  obtain ⟨hs₄, e₄, hari, hare, _⟩ := mkAbsVar_rel hs₃ (e₃.ty _ hvty) (hrin.mono e₃) har
  obtain ⟨c, s₅, hc, k₅⟩ := bind_ok k₄
  clear k₄
  obtain ⟨hs₅, e₅, hci, _, hce, _⟩ := mkEq_rel hs₄ (e₄.tm _ hali.1) hari.1 hc
  obtain ⟨hs₆, e₆, rfl⟩ := mkThm_rel hs₅ k₅
  have e₃₆ := ((e₃.trans e₄).trans e₅).trans e₆
  have hd := Deriv.absThm _ _ _ _ vname (eraseTy vty) hd₁ (by
    intro e he
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
    exact fvFree_of_fvIn hs hvty (hfree x hx) (sizeOf x) x (Nat.le_refl _) (t₁.hyps x hx)
      (collectFree_complete hs (t₁.hyps x hx)))
  rw [← hale, hlr, ← hare, ← hlr, ← halt, ← hce] at hd
  exact ⟨hs₆, e₃₆, thmOk_finish hs₆ (fun x hx => e₃₆.tm _ (t₁.hyps x hx)) (e₆.tm _ hci)
    (fun a ha => ⟨e₃₆.tm _ (t₁.axs a ha).1, fun x hx => e₃₆.tm _ ((t₁.axs a ha).2 x hx)⟩)
    (fun d hd' => DefOk.mono e₃₆ (t₁.defs d hd')) hd (fun _ he => he) hbh t₁.cover⟩

end PanZk.HolMeta
