import Std.Tactic.Do
import PanZk.HolMeta.Intern
import PanZk.HolMeta.Erase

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
  | .def rhs => tmImage s rhs
  | .abs _ p => TyProvOk s p
  | .rep _ p => TyProvOk s p

def TyNodeOk (s : Store) : TyKind → Prop
  | .var _ => True
  | .op _ prov args => TyProvOk s prov ∧ ∀ a, a ∈ args → tyImage s a

def TmNodeOk (s : Store) : TKind → Prop
  | .const _ prov ty => CProvOk s prov ∧ tyImage s ty
  | .fvar _ ty => tyImage s ty
  | .bvar _ ty => tyImage s ty
  | .app f a ty => tmImage s f ∧ tmImage s a ∧ tyImage s ty
  | .abs bty body ty => tyImage s bty ∧ tmImage s body ∧ tyImage s ty

theorem TyProvOk.mono {s s' : Store} (h : Ext s s') : {p : TyProv} → TyProvOk s p → TyProvOk s' p
  | .undef, _ => trivial
  | .def pred _, hp => h.tm pred hp

theorem CProvOk.mono {s s' : Store} (h : Ext s s') : {p : CProv} → CProvOk s p → CProvOk s' p
  | .undef, _ => trivial
  | .def rhs, hp => h.tm rhs hp
  | .abs _ _, hp => TyProvOk.mono h hp
  | .rep _ _, hp => TyProvOk.mono h hp

theorem TyNodeOk.mono {s s' : Store} (h : Ext s s') : {k : TyKind} → TyNodeOk s k → TyNodeOk s' k
  | .var _, _ => trivial
  | .op _ _ _, hk => ⟨TyProvOk.mono h hk.1, fun a ha => h.ty a (hk.2 a ha)⟩

theorem TmNodeOk.mono {s s' : Store} (h : Ext s s') : {k : TKind} → TmNodeOk s k → TmNodeOk s' k
  | .const _ _ _, hk => ⟨CProvOk.mono h hk.1, h.ty _ hk.2⟩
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
    rw [hs.inv.tmUniq p q hp hq h]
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
  · rw [h.1, cProvKey_inj hs h₁.1 h₂.1 h.2.1, hs.inv.tyUniq _ _ h₁.2 h₂.2 h.2.2]
  · rw [h.1, hs.inv.tyUniq _ _ h₁ h₂ h.2]
  · rw [h.1, hs.inv.tyUniq _ _ h₁ h₂ h.2]
  · rw [hs.inv.tmUniq _ _ h₁.1 h₂.1 h.1, hs.inv.tmUniq _ _ h₁.2.1 h₂.2.1 h.2.1,
      hs.inv.tyUniq _ _ h₁.2.2 h₂.2.2 h.2.2]
  · rw [hs.inv.tyUniq _ _ h₁.1 h₂.1 h.1, hs.inv.tmUniq _ _ h₁.2.1 h₂.2.1 h.2.1,
      hs.inv.tyUniq _ _ h₁.2.2 h₂.2.2 h.2.2]

end PanZk.HolMeta
