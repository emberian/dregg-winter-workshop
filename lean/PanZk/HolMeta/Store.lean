import Std.Tactic.Do
import PanZk.HolMeta.Intern
import PanZk.HolMeta.Erase
import PanZk.HolMeta.InstOf

/-!
The store invariant the checker keeps.

`StoreOk` is `InternInv` together with closure: the parts of an interned node
are interned. On such a store a node's key determines the node, so interning
returns a term of exactly the requested kind, and two interned terms that
differ only in identifiers are the same term. That second fact is what lets
an identifier comparison in the checker stand for equality of erased terms
in both directions.

`triple_of_rel` and `rel_of_triple` move between a statement about a
successful run and a Hoare triple that may throw.
-/

namespace PanZk.HolMeta

open PanZk.OpenTheory
open Std.Do

theorem triple_of_rel {α : Type} {x : M α} {P : Store → Prop} {Q : α → Store → Prop}
    (h : ∀ s a s', P s → x s = .ok a s' → Q a s') :
    ⦃fun s => ⌜P s⌝⦄ x ⦃⇓? a s' => ⌜Q a s'⌝⦄ := by
  intro s hP
  simp only [wp, PredTrans.apply, EStateM.run]
  split
  · rename_i a s' heq
    exact h s a s' hP heq
  · trivial

theorem rel_of_triple {α : Type} {x : M α} {P : Store → Prop} {Q : α → Store → Prop}
    (h : ⦃fun s => ⌜P s⌝⦄ x ⦃⇓? a s' => ⌜Q a s'⌝⦄) :
    ∀ s a s', P s → x s = .ok a s' → Q a s' := by
  intro s a s' hP hx
  have := h s hP
  simp only [wp, PredTrans.apply, EStateM.run, hx] at this
  exact this

/-- `s'` has every interned term and type of `s`, and the same stack,
dictionary, exports, version and options. -/
structure Ext (s s' : Store) : Prop where
  tm : ∀ t, tmImage s t → tmImage s' t
  ty : ∀ t, tyImage s t → tyImage s' t
  stack : s'.stack = s.stack
  dict : s'.dict = s.dict
  exports : s'.exports = s.exports
  version : s'.version = s.version
  options : s'.options = s.options

theorem Ext.refl (s : Store) : Ext s s :=
  ⟨fun _ h => h, fun _ h => h, rfl, rfl, rfl, rfl, rfl⟩

theorem Ext.trans {a b c : Store} (h₁ : Ext a b) (h₂ : Ext b c) : Ext a c :=
  ⟨fun t h => h₂.tm t (h₁.tm t h), fun t h => h₂.ty t (h₁.ty t h),
    h₂.stack.trans h₁.stack, h₂.dict.trans h₁.dict, h₂.exports.trans h₁.exports,
    h₂.version.trans h₁.version, h₂.options.trans h₁.options⟩

def TyProvOk (s : Store) : TyProv → Prop
  | .undef => True
  | .def pred _ => tmImage s pred

def CProvOk (s : Store) : CProv → Prop
  | .undef => True
  | .def rhs => tmImage s rhs ∧ CdefWF rhs
  | .abs _ p => TyProvOk s p
  | .rep _ p => TyProvOk s p

def TyNodeOk (s : Store) : TyKind → Prop
  | .var _ => True
  | .op _ prov args => TyProvOk s prov ∧ ∀ a, a ∈ args → tyImage s a

def TmNodeOk (s : Store) : TKind → Prop
  | .const name prov ty => CProvOk s prov ∧ tyImage s ty ∧ InstE name (eraseCProv prov) (eraseTy ty)
  | .fvar _ ty => tyImage s ty
  | .bvar _ ty => tyImage s ty
  | .app f a ty => tmImage s f ∧ tmImage s a ∧ tyImage s ty
  | .abs bty body ty => tyImage s bty ∧ tmImage s body ∧ tyImage s ty

theorem TyProvOk.mono {s s' : Store} (h : Ext s s') : {p : TyProv} → TyProvOk s p → TyProvOk s' p
  | .undef, _ => trivial
  | .def pred _, hp => h.tm pred hp

theorem CProvOk.mono {s s' : Store} (h : Ext s s') : {p : CProv} → CProvOk s p → CProvOk s' p
  | .undef, _ => trivial
  | .def rhs, hp => ⟨h.tm rhs hp.1, hp.2⟩
  | .abs _ _, hp => TyProvOk.mono h hp
  | .rep _ _, hp => TyProvOk.mono h hp

theorem TyNodeOk.mono {s s' : Store} (h : Ext s s') : {k : TyKind} → TyNodeOk s k → TyNodeOk s' k
  | .var _, _ => trivial
  | .op _ _ _, hk => ⟨TyProvOk.mono h hk.1, fun a ha => h.ty a (hk.2 a ha)⟩

theorem TmNodeOk.mono {s s' : Store} (h : Ext s s') : {k : TKind} → TmNodeOk s k → TmNodeOk s' k
  | .const _ _ _, hk => ⟨CProvOk.mono h hk.1, h.ty _ hk.2.1, hk.2.2⟩
  | .fvar _ _, hk => h.ty _ hk
  | .bvar _ _, hk => h.ty _ hk
  | .app _ _ _, hk => ⟨h.tm _ hk.1, h.tm _ hk.2.1, h.ty _ hk.2.2⟩
  | .abs _ _ _, hk => ⟨h.ty _ hk.1, h.tm _ hk.2.1, h.ty _ hk.2.2⟩

structure StoreOk (s : Store) : Prop where
  inv : InternInv s
  tmOk : ∀ t, tmImage s t → TmNodeOk s t.kind
  tyOk : ∀ t, tyImage s t → TyNodeOk s t.kind

theorem empty_storeOk (opt : CheckOptions) : StoreOk (Store.empty opt) := by
  refine ⟨empty_internInv opt, ?_, ?_⟩
  · intro t ⟨_, hk⟩
    simp [Store.empty] at hk
  · intro t ⟨_, hk⟩
    simp [Store.empty] at hk

/-!
## A key determines the node
-/

theorem tyProvKey_inj {s : Store} (hs : StoreOk s) :
    {p q : TyProv} → TyProvOk s p → TyProvOk s q → tyProvKey p = tyProvKey q → p = q
  | .undef, .undef, _, _, _ => rfl
  | .undef, .def _ _, _, _, h => by simp [tyProvKey] at h
  | .def _ _, .undef, _, _, h => by simp [tyProvKey] at h
  | .def p vs, .def q ws, hp, hq, h => by
    simp only [tyProvKey, TyProvKey.def.injEq] at h
    rw [hs.inv.tmUniq p q hp hq h.1, h.2]

theorem cProvKey_inj {s : Store} (hs : StoreOk s) :
    {p q : CProv} → CProvOk s p → CProvOk s q → cProvKey p = cProvKey q → p = q
  | .undef, .undef, _, _, _ => rfl
  | .def p, .def q, hp, hq, h => by
    simp only [cProvKey, CProvKey.def.injEq] at h
    rw [hs.inv.tmUniq p q hp.1 hq.1 h]
  | .abs n p, .abs m q, hp, hq, h => by
    simp only [cProvKey, CProvKey.abs.injEq] at h
    rw [h.1, tyProvKey_inj hs hp hq h.2]
  | .rep n p, .rep m q, hp, hq, h => by
    simp only [cProvKey, CProvKey.rep.injEq] at h
    rw [h.1, tyProvKey_inj hs hp hq h.2]
  | .undef, .def _, _, _, h => by simp [cProvKey] at h
  | .undef, .abs _ _, _, _, h => by simp [cProvKey] at h
  | .undef, .rep _ _, _, _, h => by simp [cProvKey] at h
  | .def _, .undef, _, _, h => by simp [cProvKey] at h
  | .def _, .abs _ _, _, _, h => by simp [cProvKey] at h
  | .def _, .rep _ _, _, _, h => by simp [cProvKey] at h
  | .abs _ _, .undef, _, _, h => by simp [cProvKey] at h
  | .abs _ _, .def _, _, _, h => by simp [cProvKey] at h
  | .abs _ _, .rep _ _, _, _, h => by simp [cProvKey] at h
  | .rep _ _, .undef, _, _, h => by simp [cProvKey] at h
  | .rep _ _, .def _, _, _, h => by simp [cProvKey] at h
  | .rep _ _, .abs _ _, _, _, h => by simp [cProvKey] at h

theorem tyIds_inj {s : Store} (hs : StoreOk s) :
    (as bs : List HolType) → (∀ a, a ∈ as → tyImage s a) → (∀ b, b ∈ bs → tyImage s b) →
    as.map (·.id) = bs.map (·.id) → as = bs
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | a :: as, b :: bs, ha, hb, h => by
    simp only [List.map, List.cons.injEq] at h
    rw [hs.inv.tyUniq a b (ha a List.mem_cons_self) (hb b List.mem_cons_self) h.1,
      tyIds_inj hs as bs (fun x hx => ha x (List.mem_cons_of_mem _ hx))
        (fun x hx => hb x (List.mem_cons_of_mem _ hx)) h.2]

theorem tyKey_inj {s : Store} (hs : StoreOk s) :
    {k₁ k₂ : TyKind} → TyNodeOk s k₁ → TyNodeOk s k₂ → tyKey k₁ = tyKey k₂ → k₁ = k₂
  | .var _, .var _, _, _, h => by
    simp only [tyKey, TyKey.var.injEq] at h
    rw [h]
  | .var _, .op _ _ _, _, _, h => by simp [tyKey] at h
  | .op _ _ _, .var _, _, _, h => by simp [tyKey] at h
  | .op n p as, .op m q bs, h₁, h₂, h => by
    simp only [tyKey, TyKey.op.injEq] at h
    rw [h.1, tyProvKey_inj hs h₁.1 h₂.1 h.2.1, tyIds_inj hs as bs h₁.2 h₂.2 h.2.2]

theorem tmKey_inj {s : Store} (hs : StoreOk s) :
    {k₁ k₂ : TKind} → TmNodeOk s k₁ → TmNodeOk s k₂ → tmKey k₁ = tmKey k₂ → k₁ = k₂ := by
  intro k₁ k₂ h₁ h₂ h
  cases k₁ <;> cases k₂ <;> simp only [tmKey, TmKey.const.injEq, TmKey.fvar.injEq,
    TmKey.bvar.injEq, TmKey.app.injEq, TmKey.abs.injEq, reduceCtorEq] at h
  · rw [h.1, cProvKey_inj hs h₁.1 h₂.1 h.2.1, hs.inv.tyUniq _ _ h₁.2.1 h₂.2.1 h.2.2]
  · rw [h.1, hs.inv.tyUniq _ _ h₁ h₂ h.2]
  · rw [h.1, hs.inv.tyUniq _ _ h₁ h₂ h.2]
  · rw [hs.inv.tmUniq _ _ h₁.1 h₂.1 h.1, hs.inv.tmUniq _ _ h₁.2.1 h₂.2.1 h.2.1,
      hs.inv.tyUniq _ _ h₁.2.2 h₂.2.2 h.2.2]
  · rw [hs.inv.tyUniq _ _ h₁.1 h₂.1 h.1, hs.inv.tmUniq _ _ h₁.2.1 h₂.2.1 h.2.1,
      hs.inv.tyUniq _ _ h₁.2.2 h₂.2.2 h.2.2]

/-!
## Interning
-/

theorem tyImage_insertTy {s : Store} {kind : TyKind} {t : HolType}
    (h : tyImage (insertTy s kind) t) : t = HolType.mk s.tyCount kind ∨ tyImage s t := by
  obtain ⟨k, hk⟩ := h
  simp only [insertTy] at hk
  rw [Std.HashMap.get?_insert] at hk
  cases hbeq : tyKey kind == k
  · simp [hbeq] at hk
    exact Or.inr ⟨k, hk⟩
  · simp [hbeq] at hk
    exact Or.inl hk.symm

theorem tmImage_insertTm {s : Store} {kind : TKind} {t : Term}
    (h : tmImage (insertTm s kind) t) : t = Term.mk s.tmCount kind ∨ tmImage s t := by
  obtain ⟨k, hk⟩ := h
  simp only [insertTm] at hk
  rw [Std.HashMap.get?_insert] at hk
  cases hbeq : tmKey kind == k
  · simp [hbeq] at hk
    exact Or.inr ⟨k, hk⟩
  · simp [hbeq] at hk
    exact Or.inl hk.symm

theorem ext_insertTy {s : Store} {kind : TyKind} (hg : s.tys.get? (tyKey kind) = none) :
    Ext s (insertTy s kind) := by
  refine ⟨fun _ h => h, ?_, rfl, rfl, rfl, rfl, rfl⟩
  intro t ⟨k, hk⟩
  refine ⟨k, ?_⟩
  simp only [insertTy]
  rw [Std.HashMap.get?_insert]
  cases hbeq : tyKey kind == k
  · simpa [hbeq] using hk
  · rw [← eq_of_beq hbeq, hg] at hk
    cases hk

theorem ext_insertTm {s : Store} {kind : TKind} (hg : s.tms.get? (tmKey kind) = none) :
    Ext s (insertTm s kind) := by
  refine ⟨?_, fun _ h => h, rfl, rfl, rfl, rfl, rfl⟩
  intro t ⟨k, hk⟩
  refine ⟨k, ?_⟩
  simp only [insertTm]
  rw [Std.HashMap.get?_insert]
  cases hbeq : tmKey kind == k
  · simpa [hbeq] using hk
  · rw [← eq_of_beq hbeq, hg] at hk
    cases hk

/-- Interning a type whose parts are interned returns a type of that kind. -/
theorem internTy_rel {s s' : Store} {kind : TyKind} {r : HolType}
    (hs : StoreOk s) (hk : TyNodeOk s kind) (h : internTy kind s = .ok r s') :
    StoreOk s' ∧ Ext s s' ∧ tyImage s' r ∧ r.kind = kind := by
  rw [internTy_step] at h
  split at h
  · rename_i found hg
    cases h
    have him : tyImage s r := ⟨_, hg⟩
    exact ⟨hs, Ext.refl s, him,
      tyKey_inj hs (hs.tyOk r him) hk (hs.inv.tyKeyOk _ _ hg)⟩
  · rename_i hg
    cases h
    have hext := ext_insertTy (kind := kind) hg
    refine ⟨⟨insertTy_inv s hs.inv kind, ?_, ?_⟩, hext, ?_, rfl⟩
    · intro t ht
      exact TmNodeOk.mono hext (hs.tmOk t ht)
    · intro t ht
      cases tyImage_insertTy ht with
      | inl h => rw [h]; exact TyNodeOk.mono hext hk
      | inr h => exact TyNodeOk.mono hext (hs.tyOk t h)
    · refine ⟨tyKey kind, ?_⟩
      simp [insertTy]

/-- Interning a term whose parts are interned returns a term of that kind. -/
theorem internTm_rel {s s' : Store} {kind : TKind} {r : Term}
    (hs : StoreOk s) (hk : TmNodeOk s kind) (h : internTm kind s = .ok r s') :
    StoreOk s' ∧ Ext s s' ∧ tmImage s' r ∧ r.kind = kind := by
  rw [internTm_step] at h
  split at h
  · rename_i found hg
    cases h
    have him : tmImage s r := ⟨_, hg⟩
    exact ⟨hs, Ext.refl s, him,
      tmKey_inj hs (hs.tmOk r him) hk (hs.inv.tmKeyOk _ _ hg)⟩
  · rename_i hg
    cases h
    have hext := ext_insertTm (kind := kind) hg
    refine ⟨⟨insertTm_inv s hs.inv kind, ?_, ?_⟩, hext, ?_, rfl⟩
    · intro t ht
      cases tmImage_insertTm ht with
      | inl h => rw [h]; exact TmNodeOk.mono hext hk
      | inr h => exact TmNodeOk.mono hext (hs.tmOk t h)
    · intro t ht
      exact TyNodeOk.mono hext (hs.tyOk t ht)
    · refine ⟨tmKey kind, ?_⟩
      simp [insertTm]

@[spec]
theorem internTy_spec (kind : TyKind) (s₀ : Store) :
    ⦃fun s => ⌜s = s₀ ∧ StoreOk s ∧ TyNodeOk s kind⌝⦄ internTy kind
    ⦃⇓? r s' => ⌜StoreOk s' ∧ Ext s₀ s' ∧ tyImage s' r ∧ r.kind = kind⌝⦄ :=
  triple_of_rel fun _ _ _ ⟨h0, hs, hk⟩ h => h0 ▸ internTy_rel hs hk h

@[spec]
theorem internTm_spec (kind : TKind) (s₀ : Store) :
    ⦃fun s => ⌜s = s₀ ∧ StoreOk s ∧ TmNodeOk s kind⌝⦄ internTm kind
    ⦃⇓? r s' => ⌜StoreOk s' ∧ Ext s₀ s' ∧ tmImage s' r ∧ r.kind = kind⌝⦄ :=
  triple_of_rel fun _ _ _ ⟨h0, hs, hk⟩ h => h0 ▸ internTm_rel hs hk h

/-!
## Interned terms are canonical

Two interned terms with the same erasure are the same term. Their parts are
interned and erase alike, so by induction the parts are equal, the two nodes
have one key, and the store holds one term per key.
-/

theorem tm_of_kind {s : Store} (hs : StoreOk s) {t₁ t₂ : Term}
    (h₁ : tmImage s t₁) (h₂ : tmImage s t₂) (hk : t₁.kind = t₂.kind) : t₁ = t₂ := by
  obtain ⟨k₁, hk₁⟩ := h₁
  obtain ⟨k₂, hk₂⟩ := h₂
  have e₁ := hs.inv.tmKeyOk _ _ hk₁
  have e₂ := hs.inv.tmKeyOk _ _ hk₂
  rw [hk, e₂] at e₁
  rw [e₁] at hk₂
  exact Option.some.inj (hk₁.symm.trans hk₂)

theorem ty_of_kind {s : Store} (hs : StoreOk s) {t₁ t₂ : HolType}
    (h₁ : tyImage s t₁) (h₂ : tyImage s t₂) (hk : t₁.kind = t₂.kind) : t₁ = t₂ := by
  obtain ⟨k₁, hk₁⟩ := h₁
  obtain ⟨k₂, hk₂⟩ := h₂
  have e₁ := hs.inv.tyKeyOk _ _ hk₁
  have e₂ := hs.inv.tyKeyOk _ _ hk₂
  rw [hk, e₂] at e₁
  rw [e₁] at hk₂
  exact Option.some.inj (hk₁.symm.trans hk₂)

theorem erase_inj_aux {s : Store} (hs : StoreOk s) : ∀ N : Nat,
    (∀ t₁ t₂ : Term, sizeOf t₁ ≤ N → tmImage s t₁ → tmImage s t₂ →
      eraseTm t₁ = eraseTm t₂ → t₁ = t₂) ∧
    (∀ t₁ t₂ : HolType, sizeOf t₁ ≤ N → tyImage s t₁ → tyImage s t₂ →
      eraseTy t₁ = eraseTy t₂ → t₁ = t₂) ∧
    (∀ p q : TyProv, sizeOf p ≤ N → TyProvOk s p → TyProvOk s q →
      eraseTyProv p = eraseTyProv q → p = q) ∧
    (∀ p q : CProv, sizeOf p ≤ N → CProvOk s p → CProvOk s q →
      eraseCProv p = eraseCProv q → p = q) ∧
    (∀ as bs : List HolType, sizeOf as ≤ N → (∀ a, a ∈ as → tyImage s a) →
      (∀ b, b ∈ bs → tyImage s b) → eraseTyList as = eraseTyList bs → as = bs) := by
  intro N
  induction N with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro t₁ _ h
      cases t₁
      simp at h
    · intro t₁ _ h
      cases t₁
      simp at h
    · intro p _ h
      cases p <;> simp at h
    · intro p _ h
      cases p <;> simp at h
    · intro as _ h
      cases as <;> simp at h
  | succ N ih =>
    obtain ⟨ihTm, ihTy, ihTP, ihCP, ihL⟩ := ih
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro t₁ t₂ hsz h₁ h₂ he
      apply tm_of_kind hs h₁ h₂
      have n₁ := hs.tmOk t₁ h₁
      have n₂ := hs.tmOk t₂ h₂
      obtain ⟨i₁, k₁⟩ := t₁
      obtain ⟨i₂, k₂⟩ := t₂
      simp only [Term.kind] at n₁ n₂ ⊢
      simp only [eraseTm, Term.mk.injEq, true_and] at he
      cases k₁ <;> cases k₂ <;>
        simp only [eraseTKind, TKind.const.injEq, TKind.fvar.injEq, TKind.bvar.injEq,
          TKind.app.injEq, TKind.abs.injEq, reduceCtorEq] at he
      · simp only [Term.mk.sizeOf_spec, TKind.const.sizeOf_spec] at hsz
        rw [he.1, ihCP _ _ (by omega) n₁.1 n₂.1 he.2.1, ihTy _ _ (by omega) n₁.2.1 n₂.2.1 he.2.2]
      · simp only [Term.mk.sizeOf_spec, TKind.fvar.sizeOf_spec] at hsz
        rw [he.1, ihTy _ _ (by omega) n₁ n₂ he.2]
      · simp only [Term.mk.sizeOf_spec, TKind.bvar.sizeOf_spec] at hsz
        rw [he.1, ihTy _ _ (by omega) n₁ n₂ he.2]
      · simp only [Term.mk.sizeOf_spec, TKind.app.sizeOf_spec] at hsz
        rw [ihTm _ _ (by omega) n₁.1 n₂.1 he.1, ihTm _ _ (by omega) n₁.2.1 n₂.2.1 he.2.1,
          ihTy _ _ (by omega) n₁.2.2 n₂.2.2 he.2.2]
      · simp only [Term.mk.sizeOf_spec, TKind.abs.sizeOf_spec] at hsz
        rw [ihTy _ _ (by omega) n₁.1 n₂.1 he.1, ihTm _ _ (by omega) n₁.2.1 n₂.2.1 he.2.1,
          ihTy _ _ (by omega) n₁.2.2 n₂.2.2 he.2.2]
    · intro t₁ t₂ hsz h₁ h₂ he
      apply ty_of_kind hs h₁ h₂
      have n₁ := hs.tyOk t₁ h₁
      have n₂ := hs.tyOk t₂ h₂
      obtain ⟨i₁, k₁⟩ := t₁
      obtain ⟨i₂, k₂⟩ := t₂
      simp only [HolType.kind] at n₁ n₂ ⊢
      simp only [eraseTy, HolType.mk.injEq, true_and] at he
      cases k₁ <;> cases k₂ <;>
        simp only [eraseTyKind, TyKind.var.injEq, TyKind.op.injEq, reduceCtorEq] at he
      · rw [he]
      · simp only [HolType.mk.sizeOf_spec, TyKind.op.sizeOf_spec] at hsz
        rw [he.1, ihTP _ _ (by omega) n₁.1 n₂.1 he.2.1, ihL _ _ (by omega) n₁.2 n₂.2 he.2.2]
    · intro p q hsz hp hq he
      cases p <;> cases q <;>
        simp only [eraseTyProv, TyProv.def.injEq, reduceCtorEq] at he
      · rfl
      · simp only [TyProv.def.sizeOf_spec] at hsz
        rw [ihTm _ _ (by omega) hp hq he.1, he.2]
    · intro p q hsz hp hq he
      cases p <;> cases q <;>
        simp only [eraseCProv, CProv.def.injEq, CProv.abs.injEq, CProv.rep.injEq,
          reduceCtorEq] at he
      · rfl
      · simp only [CProv.def.sizeOf_spec] at hsz
        rw [ihTm _ _ (by omega) hp.1 hq.1 he]
      · simp only [CProv.abs.sizeOf_spec] at hsz
        rw [he.1, ihTP _ _ (by omega) hp hq he.2]
      · simp only [CProv.rep.sizeOf_spec] at hsz
        rw [he.1, ihTP _ _ (by omega) hp hq he.2]
    · intro as bs hsz ha hb he
      cases as <;> cases bs <;>
        simp only [eraseTyList, List.cons.injEq, reduceCtorEq] at he
      · rfl
      · rename_i a as b bs
        simp only [List.cons.sizeOf_spec] at hsz
        rw [ihTy a b (by omega) (ha a List.mem_cons_self) (hb b List.mem_cons_self) he.1,
          ihL as bs (by omega) (fun x hx => ha x (List.mem_cons_of_mem _ hx))
            (fun x hx => hb x (List.mem_cons_of_mem _ hx)) he.2]

/-- Interned terms that erase alike are equal. -/
theorem eraseTm_inj {s : Store} (hs : StoreOk s) {t₁ t₂ : Term}
    (h₁ : tmImage s t₁) (h₂ : tmImage s t₂) (he : eraseTm t₁ = eraseTm t₂) : t₁ = t₂ :=
  (erase_inj_aux hs (sizeOf t₁)).1 t₁ t₂ (Nat.le_refl _) h₁ h₂ he

/-- Interned types that erase alike are equal. -/
theorem eraseTy_inj {s : Store} (hs : StoreOk s) {t₁ t₂ : HolType}
    (h₁ : tyImage s t₁) (h₂ : tyImage s t₂) (he : eraseTy t₁ = eraseTy t₂) : t₁ = t₂ :=
  (erase_inj_aux hs (sizeOf t₁)).2.1 t₁ t₂ (Nat.le_refl _) h₁ h₂ he

end PanZk.HolMeta
