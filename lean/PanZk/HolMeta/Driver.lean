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

/-!
## Reading the stack
-/

theorem expectTm_rel {o : Obj} {t : Term} {s s' : Store} (h : expectTm o s = .ok t s') :
    s = s' ∧ o = .tm t := by
  cases o <;> unfold expectTm at h <;>
    first
    | exact (throw_ok h).elim
    | (obtain ⟨hp, hs⟩ := pure_ok h; exact ⟨hs, by rw [hp]⟩)

theorem expectThm_rel {o : Obj} {t : Thm} {s s' : Store} (h : expectThm o s = .ok t s') :
    s = s' ∧ o = .thm t := by
  cases o <;> unfold expectThm at h <;>
    first
    | exact (throw_ok h).elim
    | (obtain ⟨hp, hs⟩ := pure_ok h; exact ⟨hs, by rw [hp]⟩)

theorem expectTy_rel {o : Obj} {t : HolType} {s s' : Store} (h : expectTy o s = .ok t s') :
    s = s' ∧ o = .ty t := by
  cases o <;> unfold expectTy at h <;>
    first
    | exact (throw_ok h).elim
    | (obtain ⟨hp, hs⟩ := pure_ok h; exact ⟨hs, by rw [hp]⟩)

theorem expectName_rel {o : Obj} {t : OTName} {s s' : Store} (h : expectName o s = .ok t s') :
    s = s' ∧ o = .name t := by
  cases o <;> unfold expectName at h <;>
    first
    | exact (throw_ok h).elim
    | (obtain ⟨hp, hs⟩ := pure_ok h; exact ⟨hs, by rw [hp]⟩)

theorem expectVar_rel {o : Obj} {t : OTName × HolType} {s s' : Store}
    (h : expectVar o s = .ok t s') : s = s' ∧ o = .var t.1 t.2 := by
  cases o <;> unfold expectVar at h <;>
    first
    | exact (throw_ok h).elim
    | (obtain ⟨hp, hs⟩ := pure_ok h; exact ⟨hs, by rw [← hp]⟩)

theorem expectConst_rel {o : Obj} {t : OTName × CProv} {s s' : Store}
    (h : expectConst o s = .ok t s') : s = s' ∧ o = .const t.1 t.2 := by
  cases o <;> unfold expectConst at h <;>
    first
    | exact (throw_ok h).elim
    | (obtain ⟨hp, hs⟩ := pure_ok h; exact ⟨hs, by rw [← hp]⟩)

theorem expectTyOp_rel {o : Obj} {t : OTName × TyProv} {s s' : Store}
    (h : expectTyOp o s = .ok t s') : s = s' ∧ o = .tyop t.1 t.2 := by
  cases o <;> unfold expectTyOp at h <;>
    first
    | exact (throw_ok h).elim
    | (obtain ⟨hp, hs⟩ := pure_ok h; exact ⟨hs, by rw [← hp]⟩)

section Pops

variable {β : Type} {s s' : Store} {b : β}

theorem pop_obj {f : Obj → M β} (hi : Inv s) (h : (pop >>= f) s = .ok b s') :
    ∃ o s₁, Inv s₁ ∧ Grow s s₁ ∧ ObjOk s₁ o ∧ f o s₁ = .ok b s' := by
  obtain ⟨o, s₁, hpop, k⟩ := bind_ok h
  obtain ⟨hi₁, g₁, ho⟩ := pop_inv hi hpop
  exact ⟨o, s₁, hi₁, g₁, ho, k⟩

theorem pop_tm {f : Term → M β} (hi : Inv s)
    (h : (pop >>= fun o => expectTm o >>= f) s = .ok b s') :
    ∃ t s₁, Inv s₁ ∧ Grow s s₁ ∧ TmIn s₁ [] t ∧ f t s₁ = .ok b s' := by
  obtain ⟨o, s₁, hi₁, g₁, ho, k⟩ := pop_obj hi h
  obtain ⟨t, s₂, he, k₂⟩ := bind_ok k
  obtain ⟨hs, rfl⟩ := expectTm_rel he
  subst hs
  exact ⟨t, s₁, hi₁, g₁, ho, k₂⟩

theorem pop_thm {f : Thm → M β} (hi : Inv s)
    (h : (pop >>= fun o => expectThm o >>= f) s = .ok b s') :
    ∃ t s₁, Inv s₁ ∧ Grow s s₁ ∧ ThmOk s₁ t ∧ f t s₁ = .ok b s' := by
  obtain ⟨o, s₁, hi₁, g₁, ho, k⟩ := pop_obj hi h
  obtain ⟨t, s₂, he, k₂⟩ := bind_ok k
  obtain ⟨hs, rfl⟩ := expectThm_rel he
  subst hs
  exact ⟨t, s₁, hi₁, g₁, ho, k₂⟩

theorem pop_ty {f : HolType → M β} (hi : Inv s)
    (h : (pop >>= fun o => expectTy o >>= f) s = .ok b s') :
    ∃ t s₁, Inv s₁ ∧ Grow s s₁ ∧ tyImage s₁ t ∧ f t s₁ = .ok b s' := by
  obtain ⟨o, s₁, hi₁, g₁, ho, k⟩ := pop_obj hi h
  obtain ⟨t, s₂, he, k₂⟩ := bind_ok k
  obtain ⟨hs, rfl⟩ := expectTy_rel he
  subst hs
  exact ⟨t, s₁, hi₁, g₁, ho, k₂⟩

theorem pop_name {f : OTName → M β} (hi : Inv s)
    (h : (pop >>= fun o => expectName o >>= f) s = .ok b s') :
    ∃ t s₁, Inv s₁ ∧ Grow s s₁ ∧ f t s₁ = .ok b s' := by
  obtain ⟨o, s₁, hi₁, g₁, ho, k⟩ := pop_obj hi h
  obtain ⟨t, s₂, he, k₂⟩ := bind_ok k
  obtain ⟨hs, rfl⟩ := expectName_rel he
  subst hs
  exact ⟨t, s₁, hi₁, g₁, k₂⟩

theorem pop_var {f : OTName × HolType → M β} (hi : Inv s)
    (h : (pop >>= fun o => expectVar o >>= f) s = .ok b s') :
    ∃ t s₁, Inv s₁ ∧ Grow s s₁ ∧ tyImage s₁ t.2 ∧ f t s₁ = .ok b s' := by
  obtain ⟨o, s₁, hi₁, g₁, ho, k⟩ := pop_obj hi h
  obtain ⟨t, s₂, he, k₂⟩ := bind_ok k
  obtain ⟨hs, rfl⟩ := expectVar_rel he
  subst hs
  exact ⟨t, s₁, hi₁, g₁, ho, k₂⟩

theorem pop_const {f : OTName × CProv → M β} (hi : Inv s)
    (h : (pop >>= fun o => expectConst o >>= f) s = .ok b s') :
    ∃ t s₁, Inv s₁ ∧ Grow s s₁ ∧ CProvOk s₁ t.2 ∧ f t s₁ = .ok b s' := by
  obtain ⟨o, s₁, hi₁, g₁, ho, k⟩ := pop_obj hi h
  obtain ⟨t, s₂, he, k₂⟩ := bind_ok k
  obtain ⟨hs, rfl⟩ := expectConst_rel he
  subst hs
  exact ⟨t, s₁, hi₁, g₁, ho, k₂⟩

theorem pop_tyop {f : OTName × TyProv → M β} (hi : Inv s)
    (h : (pop >>= fun o => expectTyOp o >>= f) s = .ok b s') :
    ∃ t s₁, Inv s₁ ∧ Grow s s₁ ∧ TyProvOk s₁ t.2 ∧ f t s₁ = .ok b s' := by
  obtain ⟨o, s₁, hi₁, g₁, ho, k⟩ := pop_obj hi h
  obtain ⟨t, s₂, he, k₂⟩ := bind_ok k
  obtain ⟨hs, rfl⟩ := expectTyOp_rel he
  subst hs
  exact ⟨t, s₁, hi₁, g₁, ho, k₂⟩

end Pops

/-- Pushing the theorem a rule returned. -/
theorem push_thm {s s₁ s' : Store} {th : Thm} {u : Unit} (hi : Inv s)
    (hr : StoreOk s₁ ∧ Ext s s₁ ∧ ThmOk s₁ th) (hp : push (.thm th) s₁ = .ok u s') : Inv s' :=
  (push_inv (o := .thm th) (inv_ext hi hr.1 hr.2.1) hr.2.2 hp).1

theorem TmIn.grow {s s' : Store} {Γ : List HolType} {t : Term} (h : Grow s s')
    (ht : TmIn s Γ t) : TmIn s' Γ t :=
  ⟨h.tm t ht.1, ht.2⟩

theorem ite_throw_ok {β : Type} {c : Prop} [Decidable c] {e : String} {jp : Unit → M β}
    {s s' : Store} {b : β}
    (h : (if c then (throw e >>= jp) else jp ()) s = .ok b s') : ¬ c ∧ jp () s = .ok b s' := by
  by_cases hc : c
  · rw [if_pos hc] at h
    obtain ⟨_, _, ht, _⟩ := bind_ok h
    exact (throw_ok ht).elim
  · rw [if_neg hc] at h
    exact ⟨hc, h⟩

theorem objsToList_go_ok {s : Store} : (o : Obj) → (acc xs : List Obj) →
    objsToList.go o acc = .ok xs → ObjOk s o → (∀ x, x ∈ acc → ObjOk s x) →
    ∀ x, x ∈ xs → ObjOk s x
  | .nil, acc, xs, h, _, hacc => by
    simp only [objsToList.go] at h
    cases h
    intro x hx
    exact hacc x (List.mem_reverse.mp hx)
  | .cons hd tl, acc, xs, h, ho, hacc => by
    simp only [objsToList.go] at h
    exact objsToList_go_ok tl (hd :: acc) xs h ho.2 (fun x hx => by
      cases hx with
      | head => exact ho.1
      | tail _ hx => exact hacc x hx)
  | .num _, _, _, h, _, _ => by simp [objsToList.go] at h
  | .name _, _, _, h, _, _ => by simp [objsToList.go] at h
  | .ty _, _, _, h, _, _ => by simp [objsToList.go] at h
  | .tyop _ _, _, _, h, _, _ => by simp [objsToList.go] at h
  | .const _ _, _, _, h, _, _ => by simp [objsToList.go] at h
  | .var _ _, _, _, h, _, _ => by simp [objsToList.go] at h
  | .tm _, _, _, h, _, _ => by simp [objsToList.go] at h
  | .thm _, _, _, h, _, _ => by simp [objsToList.go] at h

theorem readList_rel {s s' : Store} {o : Obj} {xs : List Obj}
    (h : readList o s = .ok xs s') : s = s' ∧ (ObjOk s o → ∀ x, x ∈ xs → ObjOk s x) := by
  unfold readList at h
  cases hl : objsToList o with
  | error e =>
    rw [hl] at h
    exact (throw_ok h).elim
  | ok ys =>
    rw [hl] at h
    obtain ⟨hp, hs⟩ := pure_ok h
    subst hp
    exact ⟨hs, fun ho => objsToList_go_ok o [] ys hl ho (fun _ hx => by cases hx)⟩

theorem destPair_rel {s s' : Store} {o a b : Obj} (h : destPair o s = .ok (a, b) s') :
    s = s' ∧ (ObjOk s o → ObjOk s a ∧ ObjOk s b) := by
  unfold destPair at h
  obtain ⟨xs, s₁, hr, k⟩ := bind_ok h
  obtain ⟨hs, hobj⟩ := readList_rel hr
  subst hs
  match xs, k, hobj with
  | [x, y], k, hobj =>
    obtain ⟨hp, hs⟩ := pure_ok k
    cases hp
    exact ⟨hs, fun ho => ⟨hobj ho _ (by simp), hobj ho _ (by simp)⟩⟩
  | [], k, _ => exact (throw_ok k).elim
  | [_], k, _ => exact (throw_ok k).elim
  | _ :: _ :: _ :: _, k, _ => exact (throw_ok k).elim

theorem popIndex_inv {β : Type} {f : Nat → M β} {s s' : Store} {b : β} (hi : Inv s)
    (h : (popIndex >>= f) s = .ok b s') :
    ∃ i s₁, Inv s₁ ∧ Grow s s₁ ∧ f i s₁ = .ok b s' := by
  obtain ⟨i, s₁, hpi, k⟩ := bind_ok h
  have hpair : Inv s₁ ∧ Grow s s₁ := by
    unfold popIndex at hpi
    obtain ⟨o, s₂, hi₂, g₂, _, k₂⟩ := pop_obj hi hpi
    cases o <;> first
      | exact (throw_ok k₂).elim
      | (dsimp only at k₂
         split at k₂
         · exact (throw_ok k₂).elim
         · obtain ⟨_, hs⟩ := pure_ok k₂
           exact hs ▸ ⟨hi₂, g₂⟩)
  exact ⟨i, s₁, hpair.1, hpair.2, k⟩

theorem pop_list {β : Type} {f : List Obj → M β} {s s' : Store} {b : β} (hi : Inv s)
    (h : (pop >>= fun o => readList o >>= f) s = .ok b s') :
    ∃ xs s₁, Inv s₁ ∧ Grow s s₁ ∧ (∀ x, x ∈ xs → ObjOk s₁ x) ∧ f xs s₁ = .ok b s' := by
  obtain ⟨o, s₁, hi₁, g₁, ho, k⟩ := pop_obj hi h
  obtain ⟨xs, s₂, hr, k₂⟩ := bind_ok k
  obtain ⟨hs, hobj⟩ := readList_rel hr
  subst hs
  exact ⟨xs, s₁, hi₁, g₁, hobj ho, k₂⟩

/-- The loop that reads a list of terms. -/
theorem collectTms {s s' : Store} {hs : List Obj} {ts : List Term}
    (hobj : ∀ x, x ∈ hs → ObjOk s x)
    (h : (forIn hs ([] : List Term)
      (fun h acc => (do
        let t ← expectTm h
        pure (ForInStep.yield (acc ++ [t])) : M (ForInStep (List Term)))) : M (List Term)) s =
      .ok ts s') :
    s' = s ∧ ∀ t, t ∈ ts → TmIn s [] t :=
  forIn_inv (fun ts : List Term => ∀ t, t ∈ ts → TmIn s [] t) _ s hs (by
    intro x b r s₁ hxm hb hx
    obtain ⟨t, s₂, he, kp⟩ := bind_ok hx
    obtain ⟨hs', rfl⟩ := expectTm_rel he
    subst hs'
    obtain ⟨hp, hs'⟩ := pure_ok kp
    refine ⟨hs'.symm, _, hp.symm, ?_⟩
    intro t' ht'
    cases List.mem_append.mp ht' with
    | inl h' => exact hb t' h'
    | inr h' =>
      simp only [List.mem_singleton] at h'
      exact h' ▸ hobj _ hxm) [] ts s' (fun _ h => by cases h) h

/-- The loop that reads a list of types. -/
theorem collectTys {s s' : Store} {ls : List Obj} {ts : List HolType}
    (hobj : ∀ x, x ∈ ls → ObjOk s x)
    (h : (forIn ls ([] : List HolType)
      (fun x acc => (do
        let t ← expectTy x
        pure (ForInStep.yield (acc ++ [t])) : M (ForInStep (List HolType)))) :
        M (List HolType)) s = .ok ts s') :
    s' = s ∧ ∀ t, t ∈ ts → tyImage s t :=
  forIn_inv (fun ts : List HolType => ∀ t, t ∈ ts → tyImage s t) _ s ls (by
    intro x b r s₁ hxm hb hx
    obtain ⟨t, s₂, he, kp⟩ := bind_ok hx
    obtain ⟨hs', rfl⟩ := expectTy_rel he
    subst hs'
    obtain ⟨hp, hs'⟩ := pure_ok kp
    refine ⟨hs'.symm, _, hp.symm, ?_⟩
    intro t' ht'
    cases List.mem_append.mp ht' with
    | inl h' => exact hb t' h'
    | inr h' =>
      simp only [List.mem_singleton] at h'
      exact h' ▸ hobj _ hxm) [] ts s' (fun _ h => by cases h) h

theorem sortUnique_rel {msg : String} {xs acc : List Term} {s s' : Store}
    (h : sortUnique msg xs s = .ok acc s') : s' = s ∧ ∀ z, z ∈ acc → z ∈ xs := by
  unfold sortUnique at h
  obtain ⟨acc', s₂, hloop, k₂⟩ := bind_ok h
  obtain ⟨hse, hacc⟩ := forIn_inv (fun acc : List Term => ∀ z, z ∈ acc → z ∈ xs) _ s xs (by
    intro x b r s' hxm hb hx
    by_cases hany : (b.any fun y => y.id == x.id) = true
    · rw [if_pos hany] at hx
      obtain ⟨_, _, ht, _⟩ := bind_ok hx
      exact (throw_ok ht).elim
    · rw [if_neg hany] at hx
      obtain ⟨hp, hs'⟩ := pure_ok hx
      refine ⟨hs'.symm, _, hp.symm, ?_⟩
      intro z hz
      cases mem_insertHyp hz with
      | inl h' => exact h' ▸ hxm
      | inr h' => exact hb z h') [] acc' s₂ (fun _ h => by cases h) hloop
  obtain ⟨hp, hs₁e⟩ := pure_ok k₂
  subst hp
  exact ⟨hs₁e ▸ hse, hacc⟩

theorem peek_rel {s s' : Store} {o : Obj} (h : peek s = .ok o s') : s = s' ∧ o ∈ s.stack := by
  unfold peek at h
  obtain ⟨st, s₀, hget, k⟩ := bind_ok h
  obtain ⟨hg₁, hg₂⟩ := get_ok hget
  rw [← hg₁, ← hg₂] at k
  cases hst : s.stack with
  | nil =>
    rw [hst] at k
    exact (throw_ok k).elim
  | cons o' rest =>
    rw [hst] at k
    obtain ⟨hp, hs⟩ := pure_ok k
    exact ⟨hs, hp ▸ List.mem_cons_self⟩

/-- Replacing the dictionary by well-formed objects keeps the invariant. -/
theorem inv_setDict {s : Store} (hi : Inv s) (d : Std.HashMap Nat Obj)
    (hd : ∀ i o, d.get? i = some o → ObjOk s o) : Inv { s with dict := d } := by
  have g : Grow s { s with dict := d } := ⟨fun _ h => h, fun _ h => h⟩
  exact ⟨⟨⟨hi.ok.inv.tmLt, hi.ok.inv.tmKeyOk, hi.ok.inv.tmUniq, hi.ok.inv.tyLt,
    hi.ok.inv.tyKeyOk, hi.ok.inv.tyUniq⟩, hi.ok.tmOk, hi.ok.tyOk⟩, hi.normal,
    fun o ho => ObjOk.grow g (hi.stack o ho),
    fun i o hg => ObjOk.grow g (hd i o hg),
    fun th hth => ThmOk.grow g (hi.exports th hth)⟩

/-- Exporting a well-formed theorem keeps the invariant. -/
theorem inv_export {s : Store} (hi : Inv s) (th : Thm) (hth : ThmOk s th) :
    Inv { s with exports := th :: s.exports } := by
  have g : Grow s { s with exports := th :: s.exports } := ⟨fun _ h => h, fun _ h => h⟩
  refine ⟨⟨⟨hi.ok.inv.tmLt, hi.ok.inv.tmKeyOk, hi.ok.inv.tmUniq, hi.ok.inv.tyLt,
    hi.ok.inv.tyKeyOk, hi.ok.inv.tyUniq⟩, hi.ok.tmOk, hi.ok.tyOk⟩, hi.normal,
    fun o ho => ObjOk.grow g (hi.stack o ho),
    fun i o hg => ObjOk.grow g (hi.dict i o hg), ?_⟩
  intro t ht
  cases ht with
  | head => exact ThmOk.grow g hth
  | tail _ ht => exact ThmOk.grow g (hi.exports t ht)

/-!
## The commands
-/

/-- Every command except `defineTypeOp` and `defineConstList` keeps the
invariant. Those two are not covered. -/
theorem runCmd_inv {cmd : String} {s s' : Store} (hi : Inv s)
    (hc : cmd ≠ "defineTypeOp" ∧ cmd ≠ "defineConstList")
    (h : runCmd cmd s = .ok () s') : Inv s' := by
  unfold runCmd at h
  split at h
  · -- absTerm
    obtain ⟨b, s₁, hi₁, g₁, hb, k₁⟩ := pop_tm hi h
    obtain ⟨⟨n, ty⟩, s₂, hi₂, g₂, hty, k₂⟩ := pop_var hi₁ k₁
    obtain ⟨r, s₃, hr, kp⟩ := bind_ok k₂
    obtain ⟨hs₃, e₃, hrin, _, _⟩ := mkAbsVar_rel hi₂.ok hty (hb.grow g₂) hr
    exact (push_inv (o := .tm r) (inv_ext hi₂ hs₃ e₃) hrin kp).1
  · -- absThm
    obtain ⟨th, s₁, hi₁, g₁, hth, k₁⟩ := pop_thm hi h
    obtain ⟨⟨n, ty⟩, s₂, hi₂, g₂, hty, k₂⟩ := pop_var hi₁ k₁
    obtain ⟨r, s₃, hr, kp⟩ := bind_ok k₂
    exact push_thm hi₂ (ruleAbs_rel hi₂.ok hi₂.normal hty (hth.grow g₂) hr) kp
  · -- appTerm
    obtain ⟨a, s₁, hi₁, g₁, ha, k₁⟩ := pop_tm hi h
    obtain ⟨f, s₂, hi₂, g₂, hf, k₂⟩ := pop_tm hi₁ k₁
    obtain ⟨r, s₃, hr, kp⟩ := bind_ok k₂
    have ha₂ := ha.grow g₂
    obtain ⟨hs₃, e₃, hri, cod, hcod, hrk⟩ := mkApp_rel hi₂.ok hf.1 ha₂.1 hr
    exact (push_inv (o := .tm r) (inv_ext hi₂ hs₃ e₃)
      ⟨hri, wt_app_of hf.2 ha₂.2 hcod hrk⟩ kp).1
  · -- appThm
    obtain ⟨a, s₁, hi₁, g₁, ha, k₁⟩ := pop_thm hi h
    obtain ⟨f, s₂, hi₂, g₂, hf, k₂⟩ := pop_thm hi₁ k₁
    obtain ⟨r, s₃, hr, kp⟩ := bind_ok k₂
    exact push_thm hi₂ (ruleApp_rel hi₂.ok hi₂.normal hf (ha.grow g₂) hr) kp
  · -- assume
    obtain ⟨t, s₁, hi₁, g₁, ht, k₁⟩ := pop_tm hi h
    obtain ⟨r, s₂, hr, kp⟩ := bind_ok k₁
    exact push_thm hi₁ (ruleAssume_rel hi₁.ok ht hr) kp
  · -- axiom
    obtain ⟨c, s₁, hi₁, g₁, hc', k₁⟩ := pop_tm hi h
    obtain ⟨hs, s₂, hi₂, g₂, hobj, k₂⟩ := pop_list hi₁ k₁
    obtain ⟨ts, s₃, hloop, k₃⟩ := bind_ok k₂
    obtain ⟨hse, hts⟩ := collectTms hobj hloop
    subst hse
    obtain ⟨th, s₄, hr, kp⟩ := bind_ok k₃
    exact push_thm hi₂ (ruleAxiom_rel hi₂.ok hts (hc'.grow g₂) hr) kp
  · -- betaConv
    obtain ⟨t, s₁, hi₁, g₁, ht, k₁⟩ := pop_tm hi h
    obtain ⟨r, s₂, hr, kp⟩ := bind_ok k₁
    exact push_thm hi₁ (ruleBeta_rel hi₁.ok ht hr) kp
  · -- cons
    obtain ⟨t, s₁, hi₁, g₁, ht, k₁⟩ := pop_obj hi h
    obtain ⟨hd, s₂, hi₂, g₂, hh, k₂⟩ := pop_obj hi₁ k₁
    have ht₂ := ObjOk.grow g₂ ht
    cases t <;> first
      | exact (throw_ok k₂).elim
      | exact (push_inv (o := .cons hd _) hi₂ ⟨hh, ht₂⟩ k₂).1
  · -- const
    obtain ⟨n, s₁, hi₁, g₁, k₁⟩ := pop_name hi h
    exact (push_inv (o := .const n .undef) hi₁ trivial k₁).1
  · -- constTerm
    obtain ⟨ty, s₁, hi₁, g₁, hty, k₁⟩ := pop_ty hi h
    obtain ⟨⟨n, prov⟩, s₂, hi₂, g₂, hprov, k₂⟩ := pop_const hi₁ k₁
    obtain ⟨r, s₃, hr, kp⟩ := bind_ok k₂
    obtain ⟨hs₃, e₃, hri, hrk⟩ := internTm_rel hi₂.ok (kind := .const n prov ty)
      ⟨hprov, g₂.ty _ hty⟩ hr
    refine (push_inv (o := .tm r) (inv_ext hi₂ hs₃ e₃) ⟨hri, ?_⟩ kp).1
    rw [eraseTm_kind hrk, typeOf_const hrk]
    exact ⟨Wt.const [] _ _ _ 0⟩
  · -- deductAntisym
    obtain ⟨b, s₁, hi₁, g₁, hb, k₁⟩ := pop_thm hi h
    obtain ⟨a, s₂, hi₂, g₂, ha, k₂⟩ := pop_thm hi₁ k₁
    obtain ⟨r, s₃, hr, kp⟩ := bind_ok k₂
    exact push_thm hi₂ (ruleDeduct_rel hi₂.ok ha (hb.grow g₂) hr) kp
  · -- def
    obtain ⟨i, s₁, hi₁, g₁, k₁⟩ := popIndex_inv hi h
    obtain ⟨o, s₂, hpeek, k₂⟩ := bind_ok k₁
    obtain ⟨hs₂, hmem⟩ := peek_rel hpeek
    subst hs₂
    cases k₂
    refine inv_setDict hi₁ _ ?_
    intro j o' hg
    rw [Std.HashMap.get?_insert] at hg
    split at hg
    · cases hg
      exact hi₁.stack _ hmem
    · exact hi₁.dict j o' hg
  · -- defineConst
    obtain ⟨t, s₁, hi₁, g₁, ht, k₁⟩ := pop_tm hi h
    obtain ⟨n, s₂, hi₂, g₂, k₂⟩ := pop_name hi₁ k₁
    obtain ⟨⟨prov, th, tag⟩, s₃, hr, k₃⟩ := bind_ok k₂
    have ht₂ := ht.grow g₂
    obtain ⟨hs₃, e₃, hprov, hth⟩ := ruleDefineConst_rel hi₂.ok ht₂ hr
    dsimp only at k₃ hprov hth
    subst hprov
    obtain ⟨u, s₄, hp₁, hp₂⟩ := bind_ok k₃
    obtain ⟨hi₄, g₄⟩ := push_inv (o := .const n (.def t)) (inv_ext hi₂ hs₃ e₃)
      (e₃.tm _ ht₂.1) hp₁
    exact (push_inv (o := .thm th) hi₄ (hth.grow g₄) hp₂).1
  · -- defineConstList
    exact (hc.2 rfl).elim
  · -- defineTypeOp
    exact (hc.1 rfl).elim
  · -- eqMp
    obtain ⟨b, s₁, hi₁, g₁, hb, k₁⟩ := pop_thm hi h
    obtain ⟨a, s₂, hi₂, g₂, ha, k₂⟩ := pop_thm hi₁ k₁
    obtain ⟨r, s₃, hr, kp⟩ := bind_ok k₂
    exact push_thm hi₂ (ruleEqMp_rel hi₂.ok hi₂.normal ha (hb.grow g₂) hr) kp
  · -- hdTl
    obtain ⟨o, s₁, hi₁, g₁, ho, k₁⟩ := pop_obj hi h
    cases o <;> first
      | exact (throw_ok k₁).elim
      | (obtain ⟨u, s₂, hp₁, hp₂⟩ := bind_ok k₁
         obtain ⟨hi₂, g₂⟩ := push_inv hi₁ ho.1 hp₁
         exact (push_inv hi₂ (ObjOk.grow g₂ ho.2) hp₂).1)
  · -- nil
    exact (push_inv (o := .nil) hi trivial h).1
  · -- opType
    obtain ⟨ls, s₁, hi₁, g₁, hobj, k₁⟩ := pop_list hi h
    obtain ⟨⟨n, prov⟩, s₂, hi₂, g₂, hprov, k₂⟩ := pop_tyop hi₁ k₁
    try dsimp only at k₂
    obtain ⟨args, s₃, hloop, k₃⟩ := bind_ok k₂
    obtain ⟨hse, hargs⟩ := collectTys (fun x hx => ObjOk.grow g₂ (hobj x hx)) hloop
    subst hse
    obtain ⟨r, s₄, hr, kp⟩ := bind_ok k₃
    obtain ⟨hs₄, e₄, hri, _⟩ := internTy_rel hi₂.ok (kind := .op n prov args)
      ⟨hprov, hargs⟩ hr
    exact (push_inv (o := .ty r) (inv_ext hi₂ hs₄ e₄) hri kp).1
  · -- pop
    obtain ⟨o, s₁, hi₁, g₁, ho, k₁⟩ := pop_obj hi h
    obtain ⟨_, hs⟩ := pure_ok k₁
    exact hs ▸ hi₁
  · -- pragma
    obtain ⟨o, s₁, hi₁, g₁, ho, k₁⟩ := pop_obj hi h
    obtain ⟨_, hs⟩ := pure_ok k₁
    exact hs ▸ hi₁
  · -- proveHyp
    obtain ⟨b, s₁, hi₁, g₁, hb, k₁⟩ := pop_thm hi h
    obtain ⟨a, s₂, hi₂, g₂, ha, k₂⟩ := pop_thm hi₁ k₁
    obtain ⟨r, s₃, hr, kp⟩ := bind_ok k₂
    exact push_thm hi₂ (ruleProveHyp_rel hi₂.ok hi₂.normal ha (hb.grow g₂) hr) kp
  · -- ref
    obtain ⟨i, s₁, hi₁, g₁, k₁⟩ := popIndex_inv hi h
    obtain ⟨st, s₂, hget, k₂⟩ := bind_ok k₁
    obtain ⟨hg₁, hg₂⟩ := get_ok hget
    rw [← hg₁, ← hg₂] at k₂
    cases hd : s₁.dict.get? i with
    | none =>
      rw [hd] at k₂
      exact (throw_ok k₂).elim
    | some o =>
      rw [hd] at k₂
      exact (push_inv hi₁ (hi₁.dict i o hd) k₂).1
  · -- refl
    obtain ⟨t, s₁, hi₁, g₁, ht, k₁⟩ := pop_tm hi h
    obtain ⟨r, s₂, hr, kp⟩ := bind_ok k₁
    exact push_thm hi₁ (ruleRefl_rel hi₁.ok ht hr) kp
  · -- remove
    obtain ⟨i, s₁, hi₁, g₁, k₁⟩ := popIndex_inv hi h
    obtain ⟨st, s₂, hget, k₂⟩ := bind_ok k₁
    obtain ⟨hg₁, hg₂⟩ := get_ok hget
    rw [← hg₁, ← hg₂] at k₂
    cases hd : s₁.dict.get? i with
    | none =>
      rw [hd] at k₂
      exact (throw_ok k₂).elim
    | some o =>
      rw [hd] at k₂
      obtain ⟨u, s₃, hmod, kp⟩ := bind_ok k₂
      cases hmod
      have hi₃ := inv_setDict hi₁ (s₁.dict.erase i) (fun j o' hg => by
        rw [Std.HashMap.get?_erase] at hg
        split at hg
        · cases hg
        · exact hi₁.dict j o' hg)
      have g : Grow s₁ { s₁ with dict := s₁.dict.erase i } := ⟨fun _ h => h, fun _ h => h⟩
      exact (push_inv hi₃ (ObjOk.grow g (hi₁.dict i o hd)) kp).1
  · -- subst
    obtain ⟨th, s₁, hi₁, g₁, hth, k₁⟩ := pop_thm hi h
    obtain ⟨o, s₂, hi₂, g₂, ho, k₂⟩ := pop_obj hi₁ k₁
    obtain ⟨⟨tyL, tmL⟩, s₃, hdp, k₃⟩ := bind_ok k₂
    obtain ⟨hse, hpair⟩ := destPair_rel hdp
    subst hse
    obtain ⟨hoL, hoM⟩ := hpair ho
    try dsimp only at k₃
    obtain ⟨lty, s₄, hrl, k₄⟩ := bind_ok k₃
    obtain ⟨hse, hlty⟩ := readList_rel hrl
    subst hse
    obtain ⟨tyPairs, s₅, hloop₁, k₅⟩ := bind_ok k₄
    obtain ⟨hse, htys⟩ := forIn_inv
      (fun ps : List (String × HolType) => ∀ p, p ∈ ps → tyImage s₂ p.2) _ s₂ lty (by
        intro x b r s' hxm hb hx
        obtain ⟨⟨a, b'⟩, s₆, hdp', kx⟩ := bind_ok hx
        obtain ⟨hse, hab⟩ := destPair_rel hdp'
        dsimp only at kx
        obtain ⟨nm, s₇, hen, kx₂⟩ := bind_ok kx
        obtain ⟨hse₂, hnm⟩ := expectName_rel hen
        obtain ⟨ty, s₈, het, kx₃⟩ := bind_ok kx₂
        obtain ⟨hse₃, hty⟩ := expectTy_rel het
        obtain ⟨_, kx₄⟩ := ite_throw_ok kx₃
        obtain ⟨hp, hs'⟩ := pure_ok kx₄
        refine ⟨by rw [← hs', ← hse₃, ← hse₂, ← hse], _, hp.symm, ?_⟩
        intro q hq
        cases List.mem_append.mp hq with
        | inl h' => exact hb q h'
        | inr h' =>
          simp only [List.mem_singleton] at h'
          subst h' hty
          exact (hab (hlty hoL x hxm)).2) [] tyPairs s₅ (fun _ h => by cases h) hloop₁
    have hse' := hse.symm
    subst hse'
    try dsimp only at k₅
    obtain ⟨ltm, s₆, hrl₂, k₆⟩ := bind_ok k₅
    obtain ⟨hse, hltm⟩ := readList_rel hrl₂
    subst hse
    obtain ⟨tmPairs, s₇, hloop₂, k₇⟩ := bind_ok k₆
    obtain ⟨hse, htms⟩ := forIn_inv
      (fun ps : List ((OTName × HolType) × Term) => ∀ p, p ∈ ps → TmIn s₂ [] p.2) _ s₂ ltm (by
        intro x b r s' hxm hb hx
        obtain ⟨⟨a, b'⟩, s₈, hdp', kx⟩ := bind_ok hx
        obtain ⟨hse, hab⟩ := destPair_rel hdp'
        dsimp only at kx
        obtain ⟨⟨vn, vt⟩, s₉, hev, kx₂⟩ := bind_ok kx
        obtain ⟨hse₂, _⟩ := expectVar_rel hev
        dsimp only at kx₂
        obtain ⟨tm, s₁₀, het, kx₃⟩ := bind_ok kx₂
        obtain ⟨hse₃, htm⟩ := expectTm_rel het
        obtain ⟨hp, hs'⟩ := pure_ok kx₃
        refine ⟨by rw [← hs', ← hse₃, ← hse₂, ← hse], _, hp.symm, ?_⟩
        intro q hq
        cases List.mem_append.mp hq with
        | inl h' => exact hb q h'
        | inr h' =>
          simp only [List.mem_singleton] at h'
          subst h' htm
          exact (hab (hltm hoM x hxm)).2) [] tmPairs s₇ (fun _ h => by cases h) hloop₂
    have hse' := hse.symm
    subst hse'
    try dsimp only at k₇
    obtain ⟨r, s₈, hr, kp⟩ := bind_ok k₇
    exact push_thm hi₂ (ruleSubst_rel hi₂.ok htys htms (hth.grow g₂) hr) kp
  · -- sym
    obtain ⟨st, s₁, hget, k₁⟩ := bind_ok h
    obtain ⟨hg₁, hg₂⟩ := get_ok hget
    rw [← hg₁, ← hg₂] at k₁
    obtain ⟨_, k₂⟩ := ite_throw_ok k₁
    obtain ⟨th, s₂, hi₂, g₂, hth, k₃⟩ := pop_thm hi k₂
    obtain ⟨r, s₃, hr, kp⟩ := bind_ok k₃
    exact push_thm hi₂ (ruleSym_rel hi₂.ok hi₂.normal hth hr) kp
  · -- thm
    obtain ⟨c, s₁, hi₁, g₁, hc', k₁⟩ := pop_tm hi h
    obtain ⟨hs, s₂, hi₂, g₂, hobj, k₂⟩ := pop_list hi₁ k₁
    obtain ⟨p, s₃, hi₃, g₃, hp, k₃⟩ := pop_thm hi₂ k₂
    obtain ⟨ts, s₄, hloop, k₄⟩ := bind_ok k₃
    obtain ⟨hse, hts⟩ := collectTms (fun x hx => ObjOk.grow g₃ (hobj x hx)) hloop
    subst hse
    obtain ⟨declared, s₅, hsort, k₅⟩ := bind_ok k₄
    obtain ⟨hse, hdecl⟩ := sortUnique_rel hsort
    subst hse
    try dsimp only at k₅
    obtain ⟨hchk, k₆⟩ := ite_throw_ok k₅
    obtain ⟨b, s₆, hb, k₇⟩ := bind_ok k₆
    obtain ⟨hs₆, e₆, _, _⟩ := internTy_rel hi₃.ok (kind := .op boolName .undef [])
      ⟨trivial, fun _ ha => by cases ha⟩ hb
    have hi₆ := inv_ext hi₃ hs₆ e₆
    obtain ⟨u, s₇, hloop₂, k₈⟩ := bind_ok k₇
    obtain ⟨hse, _⟩ := forIn_check (fun _ : Term => True) _ s₆ (by
      intro x r s' hx
      by_cases hbad : (x.typeOf.id != b.id) = true
      · rw [if_pos hbad] at hx
        obtain ⟨_, _, hthrow, _⟩ := bind_ok hx
        exact (throw_ok hthrow).elim
      · rw [if_neg hbad] at hx
        obtain ⟨hp', hs'⟩ := pure_ok hx
        exact ⟨hs'.symm, hp'.symm, trivial⟩) declared u s₇ hloop₂
    subst hse
    try dsimp only at k₈
    obtain ⟨_, k₉⟩ := ite_throw_ok k₈
    cases k₉
    have hsame : sameHyps declared p.hyps = true ∧ c.id = p.concl.id := by simpa using hchk
    have hd : declared = p.hyps := sameHyps_eq hi₃.ok declared p.hyps
      (fun x hx => (hts x (hdecl x hx)).1) hp.hyps hsame.1
    have hcc : c = p.concl :=
      hi₃.ok.inv.tmUniq _ _ (hc'.grow (g₂.trans g₃)).1 hp.concl hsame.2
    subst hd hcc
    exact inv_export hi₆ _ (ThmOk.mono e₆ (by cases p; exact hp))
  · -- trans
    obtain ⟨st, s₁, hget, k₁⟩ := bind_ok h
    obtain ⟨hg₁, hg₂⟩ := get_ok hget
    rw [← hg₁, ← hg₂] at k₁
    obtain ⟨_, k₂⟩ := ite_throw_ok k₁
    obtain ⟨b, s₂, hi₂, g₂, hb, k₃⟩ := pop_thm hi k₂
    obtain ⟨a, s₃, hi₃, g₃, ha, k₄⟩ := pop_thm hi₂ k₃
    obtain ⟨r, s₄, hr, kp⟩ := bind_ok k₄
    exact push_thm hi₃ (ruleTrans_rel hi₃.ok hi₃.normal ha (hb.grow g₃) hr) kp
  · -- typeOp
    obtain ⟨n, s₁, hi₁, g₁, k₁⟩ := pop_name hi h
    exact (push_inv (o := .tyop n .undef) hi₁ trivial k₁).1
  · -- var
    obtain ⟨ty, s₁, hi₁, g₁, hty, k₁⟩ := pop_ty hi h
    obtain ⟨n, s₂, hi₂, g₂, k₂⟩ := pop_name hi₁ k₁
    exact (push_inv (o := .var n ty) hi₂ (g₂.ty _ hty) k₂).1
  · -- varTerm
    obtain ⟨⟨n, ty⟩, s₁, hi₁, g₁, hty, k₁⟩ := pop_var hi h
    obtain ⟨r, s₂, hr, kp⟩ := bind_ok k₁
    obtain ⟨hs₂, e₂, hri, hrk⟩ := internTm_rel hi₁.ok (kind := .fvar n ty) hty hr
    refine (push_inv (o := .tm r) (inv_ext hi₁ hs₂ e₂) ⟨hri, ?_⟩ kp).1
    rw [eraseTm_kind hrk, typeOf_fvar hrk]
    exact ⟨Wt.fvar [] _ _ 0⟩
  · -- varType
    obtain ⟨n, s₁, hi₁, g₁, k₁⟩ := pop_name hi h
    obtain ⟨_, k₂⟩ := ite_throw_ok k₁
    obtain ⟨r, s₂, hr, kp⟩ := bind_ok k₂
    obtain ⟨hs₂, e₂, hri, _⟩ := internTy_rel hi₁.ok (kind := .var (n.comps.head?.getD ""))
      trivial hr
    exact (push_inv (o := .ty r) (inv_ext hi₁ hs₂ e₂) hri kp).1
  · -- version
    exact (throw_ok h).elim
  · -- unknown command
    exact (throw_ok h).elim

end PanZk.HolMeta
