import PanZk.HolMeta.SubstRef

/-!
The article interpreter keeps the invariant.

`Inv s` says the store satisfies `StoreOk` with the weakening options off,
and every object on the stack, in the dictionary and among the exports is
well formed: a term is interned, closed and well typed, and a theorem's
erased sequent is derivable from its recorded axioms and definitions.
-/

namespace PanZk.HolMeta

open PanZk.OpenTheory

/-- `s'` has every interned term and type of `s`. -/
structure Grow (s s' : Store) : Prop where
  tm : ∀ t, tmImage s t → tmImage s' t
  ty : ∀ t, tyImage s t → tyImage s' t

theorem Grow.refl (s : Store) : Grow s s := ⟨fun _ h => h, fun _ h => h⟩

theorem Grow.trans {a b c : Store} (h₁ : Grow a b) (h₂ : Grow b c) : Grow a c :=
  ⟨fun t h => h₂.tm t (h₁.tm t h), fun t h => h₂.ty t (h₁.ty t h)⟩

theorem Ext.grow {s s' : Store} (h : Ext s s') : Grow s s' := ⟨h.tm, h.ty⟩

def ObjOk (s : Store) : Obj → Prop
  | .num _ => True
  | .name _ => True
  | .ty t => tyImage s t
  | .tyop _ prov => TyProvOk s prov
  | .const _ prov => CProvOk s prov
  | .var _ ty => tyImage s ty
  | .tm t => TmIn s [] t
  | .thm th => ThmOk s th
  | .nil => True
  | .cons h t => ObjOk s h ∧ ObjOk s t

theorem TyProvOk.grow {s s' : Store} (h : Grow s s') : {p : TyProv} → TyProvOk s p → TyProvOk s' p
  | .undef, _ => trivial
  | .def pred _, hp => h.tm pred hp

theorem CProvOk.grow {s s' : Store} (h : Grow s s') : {p : CProv} → CProvOk s p → CProvOk s' p
  | .undef, _ => trivial
  | .def rhs, hp => h.tm rhs hp
  | .abs _ _, hp => TyProvOk.grow h hp
  | .rep _ _, hp => TyProvOk.grow h hp

theorem ThmOk.grow {s s' : Store} {th : Thm} (h : Grow s s') (ht : ThmOk s th) : ThmOk s' th :=
  ⟨fun x hx => h.tm x (ht.hyps x hx), h.tm _ ht.concl,
    fun a ha => ⟨h.tm _ (ht.axs a ha).1, fun x hx => h.tm x ((ht.axs a ha).2 x hx)⟩,
    fun d hd => by
      have := ht.defs d hd
      cases d <;> exact h.tm _ this,
    ht.deriv⟩

theorem ObjOk.grow {s s' : Store} (h : Grow s s') : {o : Obj} → ObjOk s o → ObjOk s' o
  | .num _, _ => trivial
  | .name _, _ => trivial
  | .ty _, ho => h.ty _ ho
  | .tyop _ _, ho => TyProvOk.grow h ho
  | .const _ _, ho => CProvOk.grow h ho
  | .var _ _, ho => h.ty _ ho
  | .tm _, ho => ⟨h.tm _ ho.1, ho.2⟩
  | .thm _, ho => ThmOk.grow h ho
  | .nil, _ => trivial
  | .cons _ _, ho => ⟨ObjOk.grow h ho.1, ObjOk.grow h ho.2⟩

structure Inv (s : Store) : Prop where
  ok : StoreOk s
  normal : Normal s
  stack : ∀ o, o ∈ s.stack → ObjOk s o
  dict : ∀ i o, s.dict.get? i = some o → ObjOk s o
  exports : ∀ th, th ∈ s.exports → ThmOk s th

/-- A step that keeps the stack, dictionary and exports keeps the invariant. -/
theorem inv_ext {s s' : Store} (hi : Inv s) (hs' : StoreOk s') (e : Ext s s') : Inv s' :=
  ⟨hs', hi.normal.mono e,
    fun o ho => ObjOk.grow e.grow (hi.stack o (e.stack ▸ ho)),
    fun i o hg => ObjOk.grow e.grow (hi.dict i o (e.dict ▸ hg)),
    fun th hth => (hi.exports th (e.exports ▸ hth)).mono e⟩

/-- Replacing the stack by well-formed objects keeps the invariant. -/
theorem inv_restack {s : Store} (hi : Inv s) (stk : List Obj)
    (hstk : ∀ o, o ∈ stk → ObjOk s o) :
    Inv { s with stack := stk } ∧ Grow s { s with stack := stk } := by
  have g : Grow s { s with stack := stk } := ⟨fun _ h => h, fun _ h => h⟩
  exact ⟨⟨⟨⟨hi.ok.inv.tmLt, hi.ok.inv.tmKeyOk, hi.ok.inv.tmUniq, hi.ok.inv.tyLt,
    hi.ok.inv.tyKeyOk, hi.ok.inv.tyUniq⟩, hi.ok.tmOk, hi.ok.tyOk⟩, hi.normal,
    fun o ho => ObjOk.grow g (hstk o ho),
    fun i o hg => ObjOk.grow g (hi.dict i o hg),
    fun th hth => ThmOk.grow g (hi.exports th hth)⟩, g⟩

theorem pop_inv {s s' : Store} {o : Obj} (hi : Inv s) (h : pop s = .ok o s') :
    Inv s' ∧ Grow s s' ∧ ObjOk s' o := by
  unfold pop at h
  obtain ⟨st, s₀, hget, k⟩ := bind_ok h
  obtain ⟨hg₁, hg₂⟩ := get_ok hget
  rw [← hg₁, ← hg₂] at k
  cases hst : s.stack with
  | nil =>
    rw [hst] at k
    exact (throw_ok k).elim
  | cons o' rest =>
    rw [hst] at k
    dsimp only at k
    obtain ⟨u, s₁, hmod, kp⟩ := bind_ok k
    obtain ⟨hp, hs₁⟩ := pure_ok kp
    subst hp hs₁
    cases hmod
    obtain ⟨hi', g⟩ := inv_restack hi rest
      (fun x hx => hi.stack x (hst ▸ List.mem_cons_of_mem _ hx))
    exact ⟨hi', g, ObjOk.grow g (hi.stack _ (hst ▸ List.mem_cons_self))⟩

theorem push_inv {s s' : Store} {o : Obj} {u : Unit} (hi : Inv s) (ho : ObjOk s o)
    (h : push o s = .ok u s') : Inv s' ∧ Grow s s' := by
  unfold push at h
  cases h
  exact inv_restack hi (o :: s.stack) (fun x hx => by
    cases hx with
    | head => exact ho
    | tail _ hx => exact hi.stack x hx)

end PanZk.HolMeta
