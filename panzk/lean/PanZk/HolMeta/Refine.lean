import PanZk.HolMeta.Store

/-!
What the checker's term constructors return.

Each statement is about a successful call on a store that satisfies
`StoreOk`. The store keeps the invariant and only grows, and the result is
described by its node and by its erasure.
-/

namespace PanZk.HolMeta

open PanZk.OpenTheory
open Std.Do

theorem typeOf_image {s : Store} (hs : StoreOk s) {t : Term} (h : tmImage s t) :
    tyImage s t.typeOf := by
  have hn := hs.tmOk t h
  obtain ⟨i, k⟩ := t
  cases k <;> simp only [Term.kind, TmNodeOk] at hn <;> simp only [Term.typeOf]
  · exact hn.2.1
  · exact hn
  · exact hn
  · exact hn.2.2
  · exact hn.2.2

theorem eraseTm_kind {t : Term} {k : TKind} (h : t.kind = k) :
    eraseTm t = .mk 0 (eraseTKind k) := by
  obtain ⟨i, k'⟩ := t
  simp only [Term.kind] at h
  subst h
  simp only [eraseTm]

theorem eraseTy_kind {t : HolType} {k : TyKind} (h : t.kind = k) :
    eraseTy t = .mk 0 (eraseTyKind k) := by
  obtain ⟨i, k'⟩ := t
  simp only [HolType.kind] at h
  subst h
  simp only [eraseTy]

theorem typeOf_app {t f a : Term} {ty : HolType} (h : t.kind = .app f a ty) :
    t.typeOf = ty := by
  obtain ⟨i, k⟩ := t
  simp only [Term.kind] at h
  subst h
  rfl

theorem typeOf_abs {t body : Term} {bty ty : HolType} (h : t.kind = .abs bty body ty) :
    t.typeOf = ty := by
  obtain ⟨i, k⟩ := t
  simp only [Term.kind] at h
  subst h
  rfl

theorem typeOf_const {t : Term} {n : OTName} {p : CProv} {ty : HolType}
    (h : t.kind = .const n p ty) : t.typeOf = ty := by
  obtain ⟨i, k⟩ := t
  simp only [Term.kind] at h
  subst h
  rfl

theorem typeOf_fvar {t : Term} {n : OTName} {ty : HolType}
    (h : t.kind = .fvar n ty) : t.typeOf = ty := by
  obtain ⟨i, k⟩ := t
  simp only [Term.kind] at h
  subst h
  rfl

theorem typeOf_bvar {t : Term} {n : Nat} {ty : HolType}
    (h : t.kind = .bvar n ty) : t.typeOf = ty := by
  obtain ⟨i, k⟩ := t
  simp only [Term.kind] at h
  subst h
  rfl

theorem eraseTy_arrow_kind {t a b : HolType} (h : t.kind = .op arrowName .undef [a, b]) :
    eraseTy t = arrowAt 0 (eraseTy a) (eraseTy b) := by
  rw [eraseTy_kind h]
  simp [eraseTyKind, eraseTyProv, eraseTyList, arrowAt]

theorem eraseTy_bool_kind {t : HolType} (h : t.kind = .op boolName .undef []) :
    eraseTy t = boolAt 0 := by
  rw [eraseTy_kind h]
  simp [eraseTyKind, eraseTyProv, eraseTyList, boolAt]

@[spec]
theorem mkTyVar_spec (n : String) (s₀ : Store) :
    ⦃fun s => ⌜s = s₀ ∧ StoreOk s⌝⦄ mkTyVar n
    ⦃⇓? r s' => ⌜StoreOk s' ∧ Ext s₀ s' ∧ tyImage s' r ∧ r.kind = .var n⌝⦄ :=
  triple_of_rel fun _ _ _ ⟨h0, hs⟩ h => h0 ▸ internTy_rel hs trivial h

@[spec]
theorem mkBool_spec (s₀ : Store) :
    ⦃fun s => ⌜s = s₀ ∧ StoreOk s⌝⦄ mkBool
    ⦃⇓? r s' => ⌜StoreOk s' ∧ Ext s₀ s' ∧ tyImage s' r ∧ r.kind = .op boolName .undef []⌝⦄ :=
  triple_of_rel fun _ _ _ ⟨h0, hs⟩ h =>
    h0 ▸ internTy_rel hs ⟨trivial, fun _ ha => by cases ha⟩ h

theorem mkArrow_rel {s s' : Store} {a b r : HolType} (hs : StoreOk s)
    (ha : tyImage s a) (hb : tyImage s b) (h : mkArrow a b s = .ok r s') :
    StoreOk s' ∧ Ext s s' ∧ tyImage s' r ∧ r.kind = .op arrowName .undef [a, b] :=
  internTy_rel hs ⟨trivial, fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    cases hx with
    | inl h => exact h ▸ ha
    | inr h => exact h ▸ hb⟩ h

@[spec]
theorem mkArrow_spec (a b : HolType) (s₀ : Store) :
    ⦃fun s => ⌜s = s₀ ∧ StoreOk s ∧ tyImage s a ∧ tyImage s b⌝⦄ mkArrow a b
    ⦃⇓? r s' => ⌜StoreOk s' ∧ Ext s₀ s' ∧ tyImage s' r ∧
      r.kind = .op arrowName .undef [a, b]⌝⦄ :=
  triple_of_rel fun _ _ _ ⟨h0, hs, ha, hb⟩ h => h0 ▸ mkArrow_rel hs ha hb h

/-- `mkApp` succeeds only when the operator's type is an arrow from the
argument's type. -/
theorem mkApp_rel {s s' : Store} {f a r : Term} (hs : StoreOk s)
    (hf : tmImage s f) (ha : tmImage s a) (h : mkApp f a s = .ok r s') :
    StoreOk s' ∧ Ext s s' ∧ tmImage s' r ∧
      ∃ cod, f.typeOf.kind = .op arrowName .undef [a.typeOf, cod] ∧ r.kind = .app f a cod := by
  unfold mkApp at h
  split at h
  · rename_i name dom cod hkind
    have hfty := typeOf_image hs hf
    have haty := typeOf_image hs ha
    have hnode := hs.tyOk _ hfty
    rw [hkind] at hnode
    have hdom : tyImage s dom := hnode.2 dom (by simp)
    have hcod : tyImage s cod := hnode.2 cod (by simp)
    split at h
    · cases h
    · rename_i hname
      split at h
      · cases h
      · rename_i hid
        have hname' : name = arrowName := by simpa using hname
        have hid' : dom = a.typeOf := hs.inv.tyUniq _ _ hdom haty (by simpa using hid)
        subst hname' hid'
        obtain ⟨h1, h2, h3, h4⟩ := internTm_rel hs (kind := .app f a cod) ⟨hf, ha, hcod⟩ h
        exact ⟨h1, h2, h3, cod, hkind, h4⟩
  · cases h

@[spec]
theorem mkApp_spec (f a : Term) (s₀ : Store) :
    ⦃fun s => ⌜s = s₀ ∧ StoreOk s ∧ tmImage s f ∧ tmImage s a⌝⦄ mkApp f a
    ⦃⇓? r s' => ⌜StoreOk s' ∧ Ext s₀ s' ∧ tmImage s' r ∧
      ∃ cod, f.typeOf.kind = .op arrowName .undef [a.typeOf, cod] ∧
        r.kind = .app f a cod⌝⦄ :=
  triple_of_rel fun _ _ _ ⟨h0, hs, hf, ha⟩ h => h0 ▸ mkApp_rel hs hf ha h

theorem mkAbs_rel {s s' : Store} {bty : HolType} {body r : Term} (hs : StoreOk s)
    (hb : tyImage s bty) (hbody : tmImage s body) (h : mkAbs bty body s = .ok r s') :
    StoreOk s' ∧ Ext s s' ∧ tmImage s' r ∧
      ∃ ty, ty.kind = .op arrowName .undef [bty, body.typeOf] ∧ r.kind = .abs bty body ty := by
  unfold mkAbs at h
  split at h
  · rename_i ty s₁ harr
    obtain ⟨hs₁, hext₁, hty, hkind⟩ := mkArrow_rel hs hb (typeOf_image hs hbody) harr
    obtain ⟨h1, h2, h3, h4⟩ := internTm_rel hs₁ (kind := .abs bty body ty)
      ⟨hext₁.ty _ hb, hext₁.tm _ hbody, hty⟩ h
    exact ⟨h1, hext₁.trans h2, h3, ty, hkind, h4⟩
  · cases h

@[spec]
theorem mkAbs_spec (bty : HolType) (body : Term) (s₀ : Store) :
    ⦃fun s => ⌜s = s₀ ∧ StoreOk s ∧ tyImage s bty ∧ tmImage s body⌝⦄ mkAbs bty body
    ⦃⇓? r s' => ⌜StoreOk s' ∧ Ext s₀ s' ∧ tmImage s' r ∧
      ∃ ty, ty.kind = .op arrowName .undef [bty, body.typeOf] ∧
        r.kind = .abs bty body ty⌝⦄ :=
  triple_of_rel fun _ _ _ ⟨h0, hs, hb, hbody⟩ h => h0 ▸ mkAbs_rel hs hb hbody h

/-!
## Typing of interned terms
-/

/-- An interned term whose erasure is well typed in `Γ` at the erasure of the
type its node records. -/
def TmIn (s : Store) (Γ : List HolType) (t : Term) : Prop :=
  tmImage s t ∧ Nonempty (Wt Γ (eraseTm t) (eraseTy t.typeOf))

theorem TmIn.mono {s s' : Store} {Γ : List HolType} {t : Term} (h : Ext s s')
    (ht : TmIn s Γ t) : TmIn s' Γ t :=
  ⟨h.tm t ht.1, ht.2⟩

theorem eraseTy_id (t : HolType) : (eraseTy t).id = 0 := by
  cases t
  rfl

theorem wt_app_of {Γ : List HolType} {f a r : Term} {cod : HolType}
    (wf : Nonempty (Wt Γ (eraseTm f) (eraseTy f.typeOf)))
    (wa : Nonempty (Wt Γ (eraseTm a) (eraseTy a.typeOf)))
    (hf : f.typeOf.kind = .op arrowName .undef [a.typeOf, cod])
    (hr : r.kind = .app f a cod) :
    Nonempty (Wt Γ (eraseTm r) (eraseTy r.typeOf)) := by
  obtain ⟨wf⟩ := wf
  obtain ⟨wa⟩ := wa
  rw [eraseTy_arrow_kind hf] at wf
  rw [eraseTm_kind hr, typeOf_app hr]
  exact ⟨Wt.app Γ _ _ _ _ 0 0 wf wa⟩

theorem wt_abs_of {Γ : List HolType} {bty ty : HolType} {body r : Term}
    (wb : Nonempty (Wt (eraseTy bty :: Γ) (eraseTm body) (eraseTy body.typeOf)))
    (hty : ty.kind = .op arrowName .undef [bty, body.typeOf])
    (hr : r.kind = .abs bty body ty) :
    Nonempty (Wt Γ (eraseTm r) (eraseTy r.typeOf)) := by
  obtain ⟨wb⟩ := wb
  rw [eraseTm_kind hr, typeOf_abs hr, eraseTKind, eraseTy_arrow_kind hty]
  exact ⟨Wt.abs Γ _ _ _ 0 0 wb⟩

/-!
## Equations
-/

theorem destApp_rel {s s' : Store} {t f a : Term} (h : destApp t s = .ok (f, a) s') :
    s' = s ∧ ∃ ty, t.kind = .app f a ty := by
  unfold destApp at h
  split at h
  · rename_i f' a' ty hk
    cases h
    exact ⟨rfl, ty, hk⟩
  · cases h

theorem instE_eqShape (X : HolType) :
    InstE eqName (eraseCProv .undef) (arrowAt 0 X (arrowAt 0 X (boolAt 0))) :=
  ⟨fun _ => X, rfl⟩

theorem mkEq_rel {s s' : Store} {l r e : Term} (hs : StoreOk s)
    (hl : tmImage s l) (hr : tmImage s r) (h : mkEq l r s = .ok e s') :
    StoreOk s' ∧ Ext s s' ∧ tmImage s' e ∧ l.typeOf = r.typeOf ∧
      eraseTm e = semEqTerm (eraseTm l) (eraseTm r) (eraseTy l.typeOf) ∧
      eraseTy e.typeOf = boolAt 0 := by
  unfold mkEq at h
  split at h
  · cases h
  · rename_i hid
    have hlty := typeOf_image hs hl
    have hty : l.typeOf = r.typeOf :=
      hs.inv.tyUniq _ _ hlty (typeOf_image hs hr) (by simpa using hid)
    split at h
    · cases h
    · rename_i b s₁ hb
      obtain ⟨hs₁, e₁, hbi, hbk⟩ := internTy_rel hs (kind := .op boolName .undef [])
        ⟨trivial, fun _ ha => by cases ha⟩ hb
      split at h
      · cases h
      · rename_i arr s₂ harr
        obtain ⟨hs₂, e₂, harri, harrk⟩ := mkArrow_rel hs₁ (e₁.ty _ hlty) hbi harr
        split at h
        · cases h
        · rename_i eqTy s₃ heqTy
          obtain ⟨hs₃, e₃, heqi, heqk⟩ :=
            mkArrow_rel hs₂ (e₂.ty _ (e₁.ty _ hlty)) harri heqTy
          split at h
          · cases h
          · rename_i eqc s₄ hc
            obtain ⟨hs₄, e₄, hci, hck⟩ := internTm_rel hs₃
              (kind := .const eqName .undef eqTy) ⟨trivial, heqi, by
                rw [eraseTy_arrow_kind heqk, eraseTy_arrow_kind harrk, eraseTy_bool_kind hbk]
                exact instE_eqShape _⟩ hc
            split at h
            · cases h
            · rename_i el s₅ hel
              have e₁₄ := ((e₁.trans e₂).trans e₃).trans e₄
              obtain ⟨hs₅, e₅, heli, cod₁, hcod₁, helk⟩ :=
                mkApp_rel hs₄ hci (e₁₄.tm _ hl) hel
              obtain ⟨hs₆, e₆, hei, cod₂, hcod₂, hek⟩ :=
                mkApp_rel hs₅ heli (e₅.tm _ (e₁₄.tm _ hr)) h
              rw [typeOf_const hck, heqk] at hcod₁
              simp only [TyKind.op.injEq, List.cons.injEq, true_and, and_true] at hcod₁
              subst hcod₁
              rw [typeOf_app helk, harrk] at hcod₂
              simp only [TyKind.op.injEq, List.cons.injEq, true_and, and_true] at hcod₂
              obtain ⟨_, hcod₂⟩ := hcod₂
              subst hcod₂
              refine ⟨hs₆, (e₁₄.trans e₅).trans e₆, hei, hty, ?_, ?_⟩
              · rw [eraseTm_kind hek, eraseTKind, eraseTm_kind helk, eraseTKind,
                  eraseTm_kind hck, eraseTKind, eraseTy_arrow_kind heqk,
                  eraseTy_arrow_kind harrk, eraseTy_bool_kind hbk]
                simp [semEqTerm, eraseCProv]
              · rw [typeOf_app hek, eraseTy_bool_kind hbk]

@[spec]
theorem mkEq_spec (l r : Term) (s₀ : Store) :
    ⦃fun s => ⌜s = s₀ ∧ StoreOk s ∧ tmImage s l ∧ tmImage s r⌝⦄ mkEq l r
    ⦃⇓? e s' => ⌜StoreOk s' ∧ Ext s₀ s' ∧ tmImage s' e ∧ l.typeOf = r.typeOf ∧
      eraseTm e = semEqTerm (eraseTm l) (eraseTm r) (eraseTy l.typeOf) ∧
      eraseTy e.typeOf = boolAt 0⌝⦄ :=
  triple_of_rel fun _ _ _ ⟨h0, hs, hl, hr⟩ h => h0 ▸ mkEq_rel hs hl hr h

theorem isBoolTy_kind {ty : HolType} (h : isBoolTy ty = true) :
    ty.kind = .op boolName .undef [] := by
  unfold isBoolTy at h
  split at h
  · rename_i name hk
    rw [hk, eq_of_beq h]
  · cases h

theorem isEqConst_kind {t : Term} (h : isEqConst t = true) :
    ∃ ty, t.kind = .const eqName .undef ty := by
  unfold isEqConst at h
  split at h
  · rename_i name ty hk
    exact ⟨ty, by rw [hk, eq_of_beq h]⟩
  · cases h

/-- A well-typed application of `=` whose sides have one type, at `bool`, is
the equation of the two sides. -/
theorem eq_shape {Γ : List HolType} {t f eq l r : Term} {ty₁ ty₂ ety τ : HolType}
    (ht : t.kind = .app f r ty₂) (hf : f.kind = .app eq l ty₁)
    (heq : eq.kind = .const eqName .undef ety)
    (hlr : l.typeOf = r.typeOf) (hb : ty₂.kind = .op boolName .undef [])
    (w : Wt Γ (eraseTm t) τ) :
    eraseTm t = semEqTerm (eraseTm l) (eraseTm r) (eraseTy l.typeOf) := by
  rw [eraseTm_kind ht, eraseTKind, eraseTm_kind hf, eraseTKind, eraseTm_kind heq,
    eraseTKind, eraseTy_bool_kind hb] at w ⊢
  have h₁ := eraseTy_id ty₁
  have h₃ := eraseTy_id ety
  generalize eraseTy ty₁ = e₁ at w h₁ ⊢
  generalize eraseTy ety = e₃ at w h₃ ⊢
  cases w with
  | app _ _ _ dom _ i _ wf wr =>
    cases wf with
    | app _ _ _ dom' _ j _ wc wl =>
      cases wc
      have hd := wt_erase_typeOf wr
      have hd' := wt_erase_typeOf wl
      rw [← hlr] at hd
      subst hd hd'
      simp only [arrowAt, HolType.id] at h₁ h₃
      subst h₁ h₃
      simp [semEqTerm, eraseCProv, arrowAt]

theorem destEq_rel {s s' : Store} {Γ : List HolType} {t l r : Term} {τ : HolType}
    (hs : StoreOk s) (ht : tmImage s t) (hopt : s.options.weakEq = false)
    (w : Wt Γ (eraseTm t) τ) (h : destEq t s = .ok (l, r) s') :
    s' = s ∧ tmImage s l ∧ tmImage s r ∧ l.typeOf = r.typeOf ∧
      eraseTm t = semEqTerm (eraseTm l) (eraseTm r) (eraseTy l.typeOf) := by
  unfold destEq at h
  split at h
  · cases h
  · rename_i f r' s₁ h₁
    obtain ⟨rfl, ty₂, hk₂⟩ := destApp_rel h₁
    have hn₂ := hs.tmOk t ht
    rw [hk₂] at hn₂
    split at h
    · cases h
    · rename_i eq l' s₂ h₂
      obtain ⟨rfl, ty₁, hk₁⟩ := destApp_rel h₂
      have hn₁ := hs.tmOk f hn₂.1
      rw [hk₁] at hn₁
      split at h
      · cases h
      · rename_i heq
        split at h
        · cases h
        · rename_i hchk
          cases h
          simp only [hopt, Bool.not_false, Bool.true_and, Bool.or_eq_true, bne_iff_ne, ne_eq,
            Bool.not_eq_true', not_or, Decidable.not_not, Bool.not_eq_false] at hchk
          obtain ⟨ety, hke⟩ := isEqConst_kind (by simpa using heq)
          have hty : l.typeOf = r.typeOf :=
            hs.inv.tyUniq _ _ (typeOf_image hs hn₁.2.1) (typeOf_image hs hn₂.2.1) hchk.1
          have hb := isBoolTy_kind hchk.2
          rw [typeOf_app hk₂] at hb
          exact ⟨rfl, hn₁.2.1, hn₂.2.1, hty, eq_shape hk₂ hk₁ hke hty hb w⟩

end PanZk.HolMeta
