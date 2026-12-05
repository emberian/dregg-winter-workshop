import PanZk.HolMeta.LinkCheck
import PanZk.HolMeta.EndToEnd

/-!
Moving article terms into one shared store, keeping their sharing.

The link check compares terms of different articles with ids erased and
constants' provenance forgotten. Erasing a term rebuilds it as a tree, and
the terms of real articles are DAGs whose trees are far larger. Here each
article term is instead re-interned, node by node, into one store `g` that
all articles share: `xTm` gives the interned term with the same erasure,
`xF` the interned term whose erasure is the forgotten erasure, and `xTy`
the same for types. Both are memoised by the article's own ids, which name
one term each in an accepted article's store (`InternInv.tmUniq`). In `g`
an id is a term and interned terms that erase alike are one term
(`eraseTm_inj`), so comparing ids in `g` is comparing erasures.
-/

namespace PanZk.HolMeta

open PanZk.OpenTheory
open Std

/-- The shared store and the current article's memo tables. -/
structure XS where
  g : Store
  mE : HashMap Nat Term
  mF : HashMap Nat Term
  mT : HashMap Nat HolType

abbrev XM := EStateM String XS

def liftG {α : Type} (x : M α) : XM α := fun xs =>
  match x xs.g with
  | .ok a g' => .ok a { xs with g := g' }
  | .error e g' => .error e { xs with g := g' }

mutual
/-- An article type, interned into the shared store. -/
def xTy : HolType → XM HolType
  | .mk i k => do
    match (← get).mT.get? i with
    | some T => return T
    | none =>
      let K ← xTyKind k
      let T ← liftG (internTy K)
      modify fun xs => { xs with mT := xs.mT.insert i T }
      return T
def xTyKind : TyKind → XM TyKind
  | .var n => return .var n
  | .op n p args => return .op n (← xTyProv p) (← xTyList args)
def xTyProv : TyProv → XM TyProv
  | .undef => return .undef
  | .def pred vs => return .def (← xTm pred) vs
def xTyList : List HolType → XM (List HolType)
  | [] => return []
  | t :: ts => return (← xTy t) :: (← xTyList ts)
def xCProv : CProv → XM CProv
  | .undef => return .undef
  | .def r => return .def (← xTm r)
  | .abs n p => return .abs n (← xTyProv p)
  | .rep n p => return .rep n (← xTyProv p)
/-- An article term, interned into the shared store. -/
def xTm : Term → XM Term
  | .mk i k => do
    match (← get).mE.get? i with
    | some T => return T
    | none =>
      let K ← xTKind k
      let T ← liftG (internTm K)
      modify fun xs => { xs with mE := xs.mE.insert i T }
      return T
def xTKind : TKind → XM TKind
  | .const n p ty => return .const n (← xCProv p) (← xTy ty)
  | .fvar n ty => return .fvar n (← xTy ty)
  | .bvar j ty => return .bvar j (← xTy ty)
  | .app f a ty => return .app (← xTm f) (← xTm a) (← xTy ty)
  | .abs b x ty => return .abs (← xTy b) (← xTm x) (← xTy ty)
end

mutual
/-- An article term with every constant's provenance forgotten, interned
into the shared store. -/
def xF : Term → XM Term
  | .mk i k => do
    match (← get).mF.get? i with
    | some T => return T
    | none =>
      let K ← xFKind k
      let T ← liftG (internTm K)
      modify fun xs => { xs with mF := xs.mF.insert i T }
      return T
/-- A node with its constants' provenance forgotten. The forgotten constant
of a base constant's name must be at an instance of the base constant's
type, which a defined constant of that name need not be; such a constant
is refused unless its type matches. -/
def xFKind : TKind → XM TKind
  | .const n p ty =>
    match p with
    | .undef => return .const n .undef (← xTy ty)
    | _ => do
      let TY ← xTy ty
      match primPat n with
      | none => return .const n .undef TY
      | some pat =>
        if (tyMatchE pat (eraseTy TY) []).isSome then return .const n .undef TY
        else throw s!"a defined constant has the name of a base constant, at a type that is not an instance of the base constant's: {n.comps}"
  | .fvar n ty => return .fvar n (← xTy ty)
  | .bvar j ty => return .bvar j (← xTy ty)
  | .app f a ty => return .app (← xF f) (← xF a) (← xTy ty)
  | .abs b x ty => return .abs (← xTy b) (← xF x) (← xTy ty)
end

/-! ## Correctness of the transfer -/

theorem xbind_ok {α β : Type} {x : XM α} {f : α → XM β} {s s' : XS} {b : β}
    (h : (x >>= f) s = .ok b s') : ∃ a s₁, x s = .ok a s₁ ∧ f a s₁ = .ok b s' := by
  simp only [bind, EStateM.bind] at h
  split at h
  · rename_i a s₁ hx
    exact ⟨a, s₁, hx, h⟩
  · cases h

theorem xpure_ok {α : Type} {a b : α} {s s' : XS}
    (h : (pure a : XM α) s = .ok b s') : a = b ∧ s = s' := by
  simp only [pure, EStateM.pure] at h
  cases h
  exact ⟨rfl, rfl⟩

/-- What the memo tables and the shared store satisfy, for an article
whose store is `s`. -/
structure XInv (s : Store) (xs : XS) : Prop where
  g : StoreOk xs.g
  mE : ∀ i T, xs.mE.get? i = some T → ∀ t, tmImage s t → t.id = i →
    tmImage xs.g T ∧ eraseTm T = eraseTm t
  mF : ∀ i T, xs.mF.get? i = some T → ∀ t, tmImage s t → t.id = i →
    tmImage xs.g T ∧ eraseTm T = forgetC (eraseTm t)
  mT : ∀ i T, xs.mT.get? i = some T → ∀ t, tyImage s t → t.id = i →
    tyImage xs.g T ∧ eraseTy T = eraseTy t

theorem XInv.withG {s : Store} {xs : XS} {g' : Store} (h : XInv s xs) (hg : StoreOk g')
    (he : Ext xs.g g') : XInv s { xs with g := g' } :=
  ⟨hg, fun i T hm t ht hi => let r := h.mE i T hm t ht hi; ⟨he.tm _ r.1, r.2⟩,
    fun i T hm t ht hi => let r := h.mF i T hm t ht hi; ⟨he.tm _ r.1, r.2⟩,
    fun i T hm t ht hi => let r := h.mT i T hm t ht hi; ⟨he.ty _ r.1, r.2⟩⟩

theorem liftG_internTm {xs xs' : XS} {K : TKind} {T : Term} {s : Store} (hx : XInv s xs)
    (hk : TmNodeOk xs.g K) (h : liftG (internTm K) xs = .ok T xs') :
    XInv s xs' ∧ Ext xs.g xs'.g ∧ tmImage xs'.g T ∧ T.kind = K ∧ xs' = { xs with g := xs'.g } := by
  simp only [liftG] at h
  split at h
  · rename_i a g' hi
    cases h
    obtain ⟨hg', he, him, hkd⟩ := internTm_rel hx.g hk hi
    exact ⟨hx.withG hg' he, he, him, hkd, rfl⟩
  · cases h

theorem liftG_internTy {xs xs' : XS} {K : TyKind} {T : HolType} {s : Store} (hx : XInv s xs)
    (hk : TyNodeOk xs.g K) (h : liftG (internTy K) xs = .ok T xs') :
    XInv s xs' ∧ Ext xs.g xs'.g ∧ tyImage xs'.g T ∧ T.kind = K ∧ xs' = { xs with g := xs'.g } := by
  simp only [liftG] at h
  split at h
  · rename_i a g' hi
    cases h
    obtain ⟨hg', he, him, hkd⟩ := internTy_rel hx.g hk hi
    exact ⟨hx.withG hg' he, he, him, hkd, rfl⟩
  · cases h

theorem cdefWF_of_erase {r R : Term} (he : eraseTm R = eraseTm r) (h : CdefWF r) : CdefWF R := by
  have ht : eraseTy R.typeOf = eraseTy r.typeOf := by
    rw [← typeOf_erase, ← typeOf_erase, he]
  simp only [CdefWF] at h ⊢
  rw [he, ht]
  exact h

theorem xget_ok {a s s' : XS} (h : (get : XM XS) s = .ok a s') : a = s ∧ s' = s := by
  cases h
  exact ⟨rfl, rfl⟩

theorem xmodify_ok {f : XS → XS} {u : PUnit} {s s' : XS}
    (h : (modify f : XM PUnit) s = .ok u s') : s' = f s := by
  cases h
  rfl

theorem tyImage_id_unique {s : Store} (hs : StoreOk s) {t t' : HolType} (h : tyImage s t)
    (h' : tyImage s t') (hi : t'.id = t.id) : t' = t :=
  hs.inv.tyUniq t' t h' h hi

mutual
theorem xTy_ok {s : Store} (hs : StoreOk s) : (t : HolType) → ∀ {xs xs' : XS} {T : HolType},
    XInv s xs → tyImage s t → xTy t xs = .ok T xs' →
      XInv s xs' ∧ Ext xs.g xs'.g ∧ tyImage xs'.g T ∧ eraseTy T = eraseTy t
  | .mk i k, xs, xs', T, hx, ht, h => by
    simp only [xTy] at h
    obtain ⟨a, s₁, hg, h₀⟩ := xbind_ok h
    obtain ⟨ha, hs1⟩ := xget_ok hg
    rw [ha, hs1] at h₀
    clear h
    cases hm : xs.mT.get? i with
    | some T' =>
      simp only [hm] at h₀
      obtain ⟨rfl, rfl⟩ := xpure_ok h₀
      exact ⟨hx, Ext.refl _, hx.mT i T' hm _ ht rfl⟩
    | none =>
      simp only [hm] at h₀
      obtain ⟨K, s₂, hK, h⟩ := xbind_ok h₀
      obtain ⟨hx₂, he₂, hKok, hKe⟩ := xTyKind_ok hs k hx (hs.tyOk _ ht) hK
      obtain ⟨T', s₃, hT, h⟩ := xbind_ok h
      obtain ⟨hx₃, he₃, hTim, hTk, hs₃⟩ := liftG_internTy hx₂ hKok hT
      obtain ⟨u, s₄, hmod, h⟩ := xbind_ok h
      have hs₄ := xmodify_ok hmod
      obtain ⟨rfl, rfl⟩ := xpure_ok h
      subst hs₄
      have hTe : eraseTy T' = eraseTy (.mk i k) := by
        obtain ⟨j, k'⟩ := T'
        simp only [HolType.kind] at hTk
        subst hTk
        simp only [eraseTy, hKe]
      refine ⟨⟨hx₃.g, hx₃.mE, hx₃.mF, ?_⟩, he₂.trans he₃, hTim, hTe⟩
      intro i' T'' hm' t' ht' hi'
      dsimp only at hm'
      rw [Std.HashMap.get?_insert] at hm'
      split at hm'
      · rename_i hii
        cases hm'
        have : t' = .mk i k := tyImage_id_unique hs ht ht' (by simp only [HolType.id]; exact hi'.trans (eq_of_beq hii).symm)
        subst this
        exact ⟨hTim, hTe⟩
      · exact hx₃.mT i' T'' hm' t' ht' hi'
theorem xTyKind_ok {s : Store} (hs : StoreOk s) : (k : TyKind) → ∀ {xs xs' : XS} {K : TyKind},
    XInv s xs → TyNodeOk s k → xTyKind k xs = .ok K xs' →
      XInv s xs' ∧ Ext xs.g xs'.g ∧ TyNodeOk xs'.g K ∧ eraseTyKind K = eraseTyKind k
  | .var n, xs, xs', K, hx, _, h => by
    simp only [xTyKind] at h
    obtain ⟨rfl, rfl⟩ := xpure_ok h
    exact ⟨hx, Ext.refl _, trivial, rfl⟩
  | .op n p args, xs, xs', K, hx, hk, h => by
    simp only [xTyKind] at h
    obtain ⟨P, s₁, hP, h⟩ := xbind_ok h
    obtain ⟨hx₁, he₁, hPok, hPe⟩ := xTyProv_ok hs p hx hk.1 hP
    obtain ⟨As, s₂, hA, h⟩ := xbind_ok h
    obtain ⟨hx₂, he₂, hAok, hAe⟩ := xTyList_ok hs args hx₁ hk.2 hA
    obtain ⟨rfl, rfl⟩ := xpure_ok h
    exact ⟨hx₂, he₁.trans he₂, ⟨TyProvOk.mono he₂ hPok, hAok⟩, by simp only [eraseTyKind, hPe, hAe]⟩
theorem xTyProv_ok {s : Store} (hs : StoreOk s) : (p : TyProv) → ∀ {xs xs' : XS} {P : TyProv},
    XInv s xs → TyProvOk s p → xTyProv p xs = .ok P xs' →
      XInv s xs' ∧ Ext xs.g xs'.g ∧ TyProvOk xs'.g P ∧ eraseTyProv P = eraseTyProv p
  | .undef, xs, xs', P, hx, _, h => by
    simp only [xTyProv] at h
    obtain ⟨rfl, rfl⟩ := xpure_ok h
    exact ⟨hx, Ext.refl _, trivial, rfl⟩
  | .def pred vs, xs, xs', P, hx, hp, h => by
    simp only [xTyProv] at h
    obtain ⟨R, s₁, hR, h⟩ := xbind_ok h
    obtain ⟨hx₁, he₁, hRok, hRe⟩ := xTm_ok hs pred hx hp hR
    obtain ⟨rfl, rfl⟩ := xpure_ok h
    exact ⟨hx₁, he₁, hRok, by simp only [eraseTyProv, hRe]⟩
theorem xTyList_ok {s : Store} (hs : StoreOk s) : (ts : List HolType) → ∀ {xs xs' : XS}
    {Ts : List HolType}, XInv s xs → (∀ a, a ∈ ts → tyImage s a) → xTyList ts xs = .ok Ts xs' →
      XInv s xs' ∧ Ext xs.g xs'.g ∧ (∀ a, a ∈ Ts → tyImage xs'.g a) ∧ eraseTyList Ts = eraseTyList ts
  | [], xs, xs', Ts, hx, _, h => by
    simp only [xTyList] at h
    obtain ⟨rfl, rfl⟩ := xpure_ok h
    exact ⟨hx, Ext.refl _, fun _ h => absurd h List.not_mem_nil, rfl⟩
  | t :: ts, xs, xs', Ts, hx, hts, h => by
    simp only [xTyList] at h
    obtain ⟨T, s₁, hT, h⟩ := xbind_ok h
    obtain ⟨hx₁, he₁, hTok, hTe⟩ := xTy_ok hs t hx (hts t List.mem_cons_self) hT
    obtain ⟨Ts', s₂, hTs, h⟩ := xbind_ok h
    obtain ⟨hx₂, he₂, hTsok, hTse⟩ :=
      xTyList_ok hs ts hx₁ (fun a ha => hts a (List.mem_cons_of_mem _ ha)) hTs
    obtain ⟨rfl, rfl⟩ := xpure_ok h
    refine ⟨hx₂, he₁.trans he₂, fun a ha => ?_, by simp only [eraseTyList, hTe, hTse]⟩
    rcases List.mem_cons.mp ha with rfl | ha
    · exact he₂.ty _ hTok
    · exact hTsok a ha
theorem xCProv_ok {s : Store} (hs : StoreOk s) : (p : CProv) → ∀ {xs xs' : XS} {P : CProv},
    XInv s xs → CProvOk s p → xCProv p xs = .ok P xs' →
      XInv s xs' ∧ Ext xs.g xs'.g ∧ CProvOk xs'.g P ∧ eraseCProv P = eraseCProv p
  | .undef, xs, xs', P, hx, _, h => by
    simp only [xCProv] at h
    obtain ⟨rfl, rfl⟩ := xpure_ok h
    exact ⟨hx, Ext.refl _, trivial, rfl⟩
  | .def r, xs, xs', P, hx, hp, h => by
    simp only [xCProv] at h
    obtain ⟨R, s₁, hR, h⟩ := xbind_ok h
    obtain ⟨hx₁, he₁, hRok, hRe⟩ := xTm_ok hs r hx hp.1 hR
    obtain ⟨rfl, rfl⟩ := xpure_ok h
    exact ⟨hx₁, he₁, ⟨hRok, cdefWF_of_erase hRe hp.2⟩, by simp only [eraseCProv, hRe]⟩
  | .abs n q, xs, xs', P, hx, hp, h => by
    simp only [xCProv] at h
    obtain ⟨Q, s₁, hQ, h⟩ := xbind_ok h
    obtain ⟨hx₁, he₁, hQok, hQe⟩ := xTyProv_ok hs q hx hp hQ
    obtain ⟨rfl, rfl⟩ := xpure_ok h
    exact ⟨hx₁, he₁, hQok, by simp only [eraseCProv, hQe]⟩
  | .rep n q, xs, xs', P, hx, hp, h => by
    simp only [xCProv] at h
    obtain ⟨Q, s₁, hQ, h⟩ := xbind_ok h
    obtain ⟨hx₁, he₁, hQok, hQe⟩ := xTyProv_ok hs q hx hp hQ
    obtain ⟨rfl, rfl⟩ := xpure_ok h
    exact ⟨hx₁, he₁, hQok, by simp only [eraseCProv, hQe]⟩
theorem xTm_ok {s : Store} (hs : StoreOk s) : (t : Term) → ∀ {xs xs' : XS} {T : Term},
    XInv s xs → tmImage s t → xTm t xs = .ok T xs' →
      XInv s xs' ∧ Ext xs.g xs'.g ∧ tmImage xs'.g T ∧ eraseTm T = eraseTm t
  | .mk i k, xs, xs', T, hx, ht, h => by
    simp only [xTm] at h
    obtain ⟨a, s₁, hg, h₀⟩ := xbind_ok h
    obtain ⟨ha, hs1⟩ := xget_ok hg
    rw [ha, hs1] at h₀
    clear h
    cases hm : xs.mE.get? i with
    | some T' =>
      simp only [hm] at h₀
      obtain ⟨rfl, rfl⟩ := xpure_ok h₀
      exact ⟨hx, Ext.refl _, hx.mE i T' hm _ ht rfl⟩
    | none =>
      simp only [hm] at h₀
      obtain ⟨K, s₂, hK, h⟩ := xbind_ok h₀
      obtain ⟨hx₂, he₂, hKok, hKe⟩ := xTKind_ok hs k hx (hs.tmOk _ ht) hK
      obtain ⟨T', s₃, hT, h⟩ := xbind_ok h
      obtain ⟨hx₃, he₃, hTim, hTk, hs₃⟩ := liftG_internTm hx₂ hKok hT
      obtain ⟨u, s₄, hmod, h⟩ := xbind_ok h
      have hs₄ := xmodify_ok hmod
      obtain ⟨rfl, rfl⟩ := xpure_ok h
      subst hs₄
      have hTe : eraseTm T' = eraseTm (.mk i k) := by
        obtain ⟨j, k'⟩ := T'
        simp only [Term.kind] at hTk
        subst hTk
        simp only [eraseTm, hKe]
      refine ⟨⟨hx₃.g, ?_, hx₃.mF, hx₃.mT⟩, he₂.trans he₃, hTim, hTe⟩
      intro i' T'' hm' t' ht' hi'
      dsimp only at hm'
      rw [Std.HashMap.get?_insert] at hm'
      split at hm'
      · rename_i hii
        cases hm'
        have : t' = .mk i k := hs.inv.tmUniq t' _ ht' ht (by simp only [Term.id]; exact hi'.trans (eq_of_beq hii).symm)
        subst this
        exact ⟨hTim, hTe⟩
      · exact hx₃.mE i' T'' hm' t' ht' hi'
theorem xTKind_ok {s : Store} (hs : StoreOk s) : (k : TKind) → ∀ {xs xs' : XS} {K : TKind},
    XInv s xs → TmNodeOk s k → xTKind k xs = .ok K xs' →
      XInv s xs' ∧ Ext xs.g xs'.g ∧ TmNodeOk xs'.g K ∧ eraseTKind K = eraseTKind k
  | .const n p ty, xs, xs', K, hx, hk, h => by
    simp only [xTKind] at h
    obtain ⟨P, s₁, hP, h⟩ := xbind_ok h
    obtain ⟨hx₁, he₁, hPok, hPe⟩ := xCProv_ok hs p hx hk.1 hP
    obtain ⟨TY, s₂, hTY, h⟩ := xbind_ok h
    obtain ⟨hx₂, he₂, hTYok, hTYe⟩ := xTy_ok hs ty hx₁ hk.2.1 hTY
    obtain ⟨rfl, rfl⟩ := xpure_ok h
    refine ⟨hx₂, he₁.trans he₂, ⟨CProvOk.mono he₂ hPok, hTYok, ?_⟩,
      by simp only [eraseTKind, hPe, hTYe]⟩
    rw [hPe, hTYe]
    exact hk.2.2
  | .fvar n ty, xs, xs', K, hx, hk, h => by
    simp only [xTKind] at h
    obtain ⟨TY, s₁, hTY, h⟩ := xbind_ok h
    obtain ⟨hx₁, he₁, hTYok, hTYe⟩ := xTy_ok hs ty hx hk hTY
    obtain ⟨rfl, rfl⟩ := xpure_ok h
    exact ⟨hx₁, he₁, hTYok, by simp only [eraseTKind, hTYe]⟩
  | .bvar j ty, xs, xs', K, hx, hk, h => by
    simp only [xTKind] at h
    obtain ⟨TY, s₁, hTY, h⟩ := xbind_ok h
    obtain ⟨hx₁, he₁, hTYok, hTYe⟩ := xTy_ok hs ty hx hk hTY
    obtain ⟨rfl, rfl⟩ := xpure_ok h
    exact ⟨hx₁, he₁, hTYok, by simp only [eraseTKind, hTYe]⟩
  | .app f a ty, xs, xs', K, hx, hk, h => by
    simp only [xTKind] at h
    obtain ⟨F, s₁, hF, h⟩ := xbind_ok h
    obtain ⟨hx₁, he₁, hFok, hFe⟩ := xTm_ok hs f hx hk.1 hF
    obtain ⟨A, s₂, hA, h⟩ := xbind_ok h
    obtain ⟨hx₂, he₂, hAok, hAe⟩ := xTm_ok hs a hx₁ hk.2.1 hA
    obtain ⟨TY, s₃, hTY, h⟩ := xbind_ok h
    obtain ⟨hx₃, he₃, hTYok, hTYe⟩ := xTy_ok hs ty hx₂ hk.2.2 hTY
    obtain ⟨rfl, rfl⟩ := xpure_ok h
    exact ⟨hx₃, he₁.trans (he₂.trans he₃),
      ⟨he₃.tm _ (he₂.tm _ hFok), he₃.tm _ hAok, hTYok⟩, by simp only [eraseTKind, hFe, hAe, hTYe]⟩
  | .abs b x ty, xs, xs', K, hx, hk, h => by
    simp only [xTKind] at h
    obtain ⟨B, s₁, hB, h⟩ := xbind_ok h
    obtain ⟨hx₁, he₁, hBok, hBe⟩ := xTy_ok hs b hx hk.1 hB
    obtain ⟨X, s₂, hX, h⟩ := xbind_ok h
    obtain ⟨hx₂, he₂, hXok, hXe⟩ := xTm_ok hs x hx₁ hk.2.1 hX
    obtain ⟨TY, s₃, hTY, h⟩ := xbind_ok h
    obtain ⟨hx₃, he₃, hTYok, hTYe⟩ := xTy_ok hs ty hx₂ hk.2.2 hTY
    obtain ⟨rfl, rfl⟩ := xpure_ok h
    exact ⟨hx₃, he₁.trans (he₂.trans he₃),
      ⟨he₃.ty _ (he₂.ty _ hBok), he₃.tm _ hXok, hTYok⟩, by simp only [eraseTKind, hBe, hXe, hTYe]⟩
end

theorem instE_undef_of_none {n : OTName} {ty : HolType} (h : primPat n = none) :
    InstE n .undef ty := by
  simp only [InstE, genTyE, h]

theorem xF_ok {s : Store} (hs : StoreOk s) : (t : Term) → ∀ {xs xs' : XS} {T : Term},
    XInv s xs → tmImage s t → xF t xs = .ok T xs' →
      XInv s xs' ∧ Ext xs.g xs'.g ∧ tmImage xs'.g T ∧ eraseTm T = forgetC (eraseTm t)
  | .mk i k, xs, xs', T, hx, ht, h => by
    simp only [xF] at h
    obtain ⟨a, s₁, hg, h₀⟩ := xbind_ok h
    obtain ⟨ha, hs1⟩ := xget_ok hg
    rw [ha, hs1] at h₀
    clear h
    cases hm : xs.mF.get? i with
    | some T' =>
      simp only [hm] at h₀
      obtain ⟨rfl, rfl⟩ := xpure_ok h₀
      exact ⟨hx, Ext.refl _, hx.mF i T' hm _ ht rfl⟩
    | none =>
      simp only [hm] at h₀
      obtain ⟨K, s₂, hK, h⟩ := xbind_ok h₀
      have hnode := hs.tmOk _ ht
      simp only [Term.kind] at hnode
      -- the node interned, its validity in the shared store, and its erasure
      have hKr : XInv s s₂ ∧ Ext xs.g s₂.g ∧ TmNodeOk s₂.g K ∧
          eraseTm (.mk 0 K) = forgetC (eraseTm (.mk i k)) := by
        cases k with
        | const n p ty =>
          cases p with
          | undef =>
            simp only [xFKind] at hK
            obtain ⟨TY, s₃, hTY, hK⟩ := xbind_ok hK
            obtain ⟨hx₁, he₁, hTYok, hTYe⟩ := xTy_ok hs ty hx hnode.2.1 hTY
            obtain ⟨rfl, rfl⟩ := xpure_ok hK
            refine ⟨hx₁, he₁, ⟨trivial, hTYok, ?_⟩, ?_⟩
            · have := hnode.2.2
              rw [hTYe]
              exact this
            · simp only [eraseTm, eraseTKind, eraseCProv, forgetC, hTYe]
          | _ =>
            simp only [xFKind] at hK
            obtain ⟨TY, s₃, hTY, hK⟩ := xbind_ok hK
            obtain ⟨hx₁, he₁, hTYok, hTYe⟩ := xTy_ok hs ty hx hnode.2.1 hTY
            cases hpn : primPat n with
            | none =>
              rw [hpn] at hK
              obtain ⟨rfl, rfl⟩ := xpure_ok hK
              exact ⟨hx₁, he₁, ⟨trivial, hTYok, instE_undef_of_none hpn⟩,
                by simp only [eraseTm, eraseTKind, eraseCProv, forgetC, hTYe]⟩
            | some pat =>
              rw [hpn] at hK
              by_cases hm : (tyMatchE pat (eraseTy TY) []).isSome = true
              · simp only [hm, ite_true] at hK
                obtain ⟨rfl, rfl⟩ := xpure_ok hK
                refine ⟨hx₁, he₁, ⟨trivial, hTYok, ?_⟩,
                  by simp only [eraseTm, eraseTKind, eraseCProv, forgetC, hTYe]⟩
                obtain ⟨σ, hσ⟩ := Option.isSome_iff_exists.mp hm
                simp only [InstE, genTyE, hpn]
                exact tyMatchE_inst hσ
              · simp only [hm, Bool.false_eq_true, ite_false] at hK
                cases hK
        | fvar n ty =>
          simp only [xFKind] at hK
          obtain ⟨TY, s₃, hTY, hK⟩ := xbind_ok hK
          obtain ⟨hx₁, he₁, hTYok, hTYe⟩ := xTy_ok hs ty hx hnode hTY
          obtain ⟨rfl, rfl⟩ := xpure_ok hK
          exact ⟨hx₁, he₁, hTYok, by simp only [eraseTm, eraseTKind, forgetC, hTYe]⟩
        | bvar j ty =>
          simp only [xFKind] at hK
          obtain ⟨TY, s₃, hTY, hK⟩ := xbind_ok hK
          obtain ⟨hx₁, he₁, hTYok, hTYe⟩ := xTy_ok hs ty hx hnode hTY
          obtain ⟨rfl, rfl⟩ := xpure_ok hK
          exact ⟨hx₁, he₁, hTYok, by simp only [eraseTm, eraseTKind, forgetC, hTYe]⟩
        | app f a ty =>
          simp only [xFKind] at hK
          obtain ⟨F, s₃, hF, hK⟩ := xbind_ok hK
          obtain ⟨hx₁, he₁, hFok, hFe⟩ := xF_ok hs f hx hnode.1 hF
          obtain ⟨A, s₄, hA, hK⟩ := xbind_ok hK
          obtain ⟨hx₂, he₂, hAok, hAe⟩ := xF_ok hs a hx₁ hnode.2.1 hA
          obtain ⟨TY, s₅, hTY, hK⟩ := xbind_ok hK
          obtain ⟨hx₃, he₃, hTYok, hTYe⟩ := xTy_ok hs ty hx₂ hnode.2.2 hTY
          obtain ⟨rfl, rfl⟩ := xpure_ok hK
          refine ⟨hx₃, he₁.trans (he₂.trans he₃), ⟨he₃.tm _ (he₂.tm _ hFok), he₃.tm _ hAok, hTYok⟩, ?_⟩
          simp only [eraseTm, eraseTKind, forgetC] at hFe hAe ⊢
          rw [hFe, hAe, hTYe]
        | abs b x ty =>
          simp only [xFKind] at hK
          obtain ⟨B, s₃, hB, hK⟩ := xbind_ok hK
          obtain ⟨hx₁, he₁, hBok, hBe⟩ := xTy_ok hs b hx hnode.1 hB
          obtain ⟨X, s₄, hX, hK⟩ := xbind_ok hK
          obtain ⟨hx₂, he₂, hXok, hXe⟩ := xF_ok hs x hx₁ hnode.2.1 hX
          obtain ⟨TY, s₅, hTY, hK⟩ := xbind_ok hK
          obtain ⟨hx₃, he₃, hTYok, hTYe⟩ := xTy_ok hs ty hx₂ hnode.2.2 hTY
          obtain ⟨rfl, rfl⟩ := xpure_ok hK
          refine ⟨hx₃, he₁.trans (he₂.trans he₃), ⟨he₃.ty _ (he₂.ty _ hBok), he₃.tm _ hXok, hTYok⟩, ?_⟩
          simp only [eraseTm, eraseTKind, forgetC] at hXe ⊢
          rw [hBe, hXe, hTYe]
      obtain ⟨hx₂, he₂, hKok, hKe⟩ := hKr
      obtain ⟨T', s₃, hT, h⟩ := xbind_ok h
      obtain ⟨hx₃, he₃, hTim, hTk, hs₃⟩ := liftG_internTm hx₂ hKok hT
      obtain ⟨u, s₄, hmod, h⟩ := xbind_ok h
      have hs₄ := xmodify_ok hmod
      obtain ⟨rfl, rfl⟩ := xpure_ok h
      subst hs₄
      have hTe : eraseTm T' = forgetC (eraseTm (.mk i k)) := by
        obtain ⟨j, k'⟩ := T'
        simp only [Term.kind] at hTk
        subst hTk
        rw [← hKe]
        rfl
      refine ⟨⟨hx₃.g, hx₃.mE, ?_, hx₃.mT⟩, he₂.trans he₃, hTim, hTe⟩
      intro i' T'' hm' t' ht' hi'
      dsimp only at hm'
      rw [Std.HashMap.get?_insert] at hm'
      split at hm'
      · rename_i hii
        cases hm'
        have : t' = .mk i k := hs.inv.tmUniq t' _ ht' ht (by simp only [Term.id]; exact hi'.trans (eq_of_beq hii).symm)
        subst this
        exact ⟨hTim, hTe⟩
      · exact hx₃.mF i' T'' hm' t' ht' hi'

end PanZk.HolMeta
