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
  · exact hn.2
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

end PanZk.HolMeta
