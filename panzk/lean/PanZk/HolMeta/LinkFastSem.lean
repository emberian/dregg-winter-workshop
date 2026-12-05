import PanZk.HolMeta.SemLink
import PanZk.HolMeta.LinkFastBase

/-!
Fast shared-store semantic link check covering both constant definitions (`cdef`)
and type definitions (`tdef`), with complete provenance erasure (`forgetTy` + `forgetC`),
type-instance axiom resolution, constant-definition equation discharge, and `bool_defs` base
discharge.

Every article's exports, axioms, and definitions (including nested `wdefs` of `defineTypeOp`)
are transferred once into a shared interning store `g` with all constant and type-operator
provenances forgotten (`xTyF`, `xTmF`), memoised by the article's own ids. In `g`, equal
complete erasures (`forgetAll` / `forgetTy`) are equal ids (`id_eq_iff`).

`linkFastSem_sound`: when `linkFastSem` returns `(Dx, ls, u)`, `LinkDAGWF [] [] (eLD Dx)`
holds and `linked_sem_sat` applies to every article's exports, given that the returned open
axioms hold in `linkModel (eLD Dx) V`.
`linkFastSem_bool`: when `baseOpenSemF u = true` as well, every export of every article
holds unconditionally in `linkModel (eLD Dx) V`.
-/

namespace PanZk.HolMeta

open PanZk.OpenTheory
open Std

/-! ## Complete-erasure transfer into one shared store -/

structure XFS where
  g : Store
  mT : HashMap Nat HolType
  mF : HashMap Nat Term

abbrev XFM := EStateM String XFS

def liftFG {α : Type} (x : M α) : XFM α := fun xs =>
  match x xs.g with
  | .ok a g' => .ok a { xs with g := g' }
  | .error e g' => .error e { xs with g := g' }

mutual
/-- Transfer a type with every operator provenance forgotten (`forgetTy`). -/
def xTyF : HolType → XFM HolType
  | .mk i k => do
    match (← get).mT.get? i with
    | some T => return T
    | none =>
      let K ← xTyFKind k
      let T ← liftFG (internTy K)
      modify fun xs => { xs with mT := xs.mT.insert i T }
      return T

def xTyFKind : TyKind → XFM TyKind
  | .var n => return .var n
  | .op n _ args => return .op n .undef (← xTyFList args)

def xTyFList : List HolType → XFM (List HolType)
  | [] => return []
  | t :: ts => return (← xTyF t) :: (← xTyFList ts)
end

mutual
/-- Transfer a term with every constant and type-operator provenance forgotten (`forgetAll`). -/
def xTmF : Term → XFM Term
  | .mk i k => do
    match (← get).mF.get? i with
    | some T => return T
    | none =>
      let K ← xTmFKind k
      let T ← liftFG (internTm K)
      modify fun xs => { xs with mF := xs.mF.insert i T }
      return T

def xTmFKind : TKind → XFM TKind
  | .const n _ ty => do
    let TY ← xTyF ty
    match primPat n with
    | none => return .const n .undef TY
    | some pat =>
      if (tyMatchE pat (eraseTy TY) []).isSome then return .const n .undef TY
      else throw s!"a defined constant has the name of a base constant, at a type that is not an instance of the base constant's type ({n.pp})"
  | .fvar n ty => return .fvar n (← xTyF ty)
  | .bvar j ty => return .bvar j (← xTyF ty)
  | .app f a ty => return .app (← xTmF f) (← xTmF a) (← xTyF ty)
  | .abs b x ty => return .abs (← xTyF b) (← xTmF x) (← xTyF ty)
end

/-! ## Correctness of complete-erasure transfer -/

theorem xfbind_ok {α β : Type} {x : XFM α} {f : α → XFM β} {s s' : XFS} {b : β}
    (h : (x >>= f) s = .ok b s') : ∃ a s₁, x s = .ok a s₁ ∧ f a s₁ = .ok b s' := by
  simp only [bind, EStateM.bind] at h
  split at h
  · rename_i a s₁ hx; exact ⟨a, s₁, hx, h⟩
  · cases h

theorem xfpure_ok {α : Type} {a b : α} {s s' : XFS}
    (h : (pure a : XFM α) s = .ok b s') : a = b ∧ s = s' := by
  simp only [pure, EStateM.pure] at h
  cases h
  exact ⟨rfl, rfl⟩

theorem xfget_ok {a s s' : XFS} (h : (get : XFM XFS) s = .ok a s') : a = s ∧ s' = s := by
  cases h; exact ⟨rfl, rfl⟩

theorem xfmodify_ok {f : XFS → XFS} {u : PUnit} {s s' : XFS}
    (h : (modify f : XFM PUnit) s = .ok u s') : s' = f s := by
  cases h; rfl

structure XFInv (s : Store) (xs : XFS) : Prop where
  g : StoreOk xs.g
  mT : ∀ i T, xs.mT.get? i = some T → ∀ t, tyImage s t → t.id = i →
    tyImage xs.g T ∧ eraseTy T = forgetTy t
  mF : ∀ i T, xs.mF.get? i = some T → ∀ t, tmImage s t → t.id = i →
    tmImage xs.g T ∧ eraseTm T = forgetAll t

theorem XFInv.withG {s : Store} {xs : XFS} {g' : Store} (h : XFInv s xs) (hg : StoreOk g')
    (he : Ext xs.g g') : XFInv s { xs with g := g' } :=
  ⟨hg, fun i T hm t ht hi => let r := h.mT i T hm t ht hi; ⟨he.ty _ r.1, r.2⟩,
    fun i T hm t ht hi => let r := h.mF i T hm t ht hi; ⟨he.tm _ r.1, r.2⟩⟩

theorem liftFG_internTy {xs xs' : XFS} {K : TyKind} {T : HolType} {s : Store} (hx : XFInv s xs)
    (hk : TyNodeOk xs.g K) (h : liftFG (internTy K) xs = .ok T xs') :
    XFInv s xs' ∧ Ext xs.g xs'.g ∧ tyImage xs'.g T ∧ T.kind = K ∧ xs' = { xs with g := xs'.g } := by
  simp only [liftFG] at h
  split at h
  · rename_i a g' hi
    cases h
    obtain ⟨hg', he, him, hkd⟩ := internTy_rel hx.g hk hi
    exact ⟨hx.withG hg' he, he, him, hkd, rfl⟩
  · cases h

theorem liftFG_internTm {xs xs' : XFS} {K : TKind} {T : Term} {s : Store} (hx : XFInv s xs)
    (hk : TmNodeOk xs.g K) (h : liftFG (internTm K) xs = .ok T xs') :
    XFInv s xs' ∧ Ext xs.g xs'.g ∧ tmImage xs'.g T ∧ T.kind = K ∧ xs' = { xs with g := xs'.g } := by
  simp only [liftFG] at h
  split at h
  · rename_i a g' hi
    cases h
    obtain ⟨hg', he, him, hkd⟩ := internTm_rel hx.g hk hi
    exact ⟨hx.withG hg' he, he, him, hkd, rfl⟩
  · cases h

mutual
theorem xTyF_ok {s : Store} (hs : StoreOk s) : (t : HolType) → ∀ {xs xs' : XFS} {T : HolType},
    XFInv s xs → tyImage s t → xTyF t xs = .ok T xs' →
      XFInv s xs' ∧ Ext xs.g xs'.g ∧ tyImage xs'.g T ∧ eraseTy T = forgetTy t
  | .mk i k, xs, xs', T, hx, ht, h => by
    simp only [xTyF] at h
    obtain ⟨a, s₁, hg, h₀⟩ := xfbind_ok h
    obtain ⟨ha, hs1⟩ := xfget_ok hg
    rw [ha, hs1] at h₀
    clear h
    cases hm : xs.mT.get? i with
    | some T' =>
      simp only [hm] at h₀
      obtain ⟨rfl, rfl⟩ := xfpure_ok h₀
      exact ⟨hx, Ext.refl _, hx.mT i T' hm _ ht rfl⟩
    | none =>
      simp only [hm] at h₀
      obtain ⟨K, s₂, hK, h⟩ := xfbind_ok h₀
      obtain ⟨hx₂, he₂, hKok, hKe⟩ := xTyFKind_ok hs k hx (hs.tyOk _ ht) hK
      obtain ⟨T', s₃, hT, h⟩ := xfbind_ok h
      obtain ⟨hx₃, he₃, hTim, hTk, hs₃⟩ := liftFG_internTy hx₂ hKok hT
      obtain ⟨u, s₄, hmod, h⟩ := xfbind_ok h
      have hs₄ := xfmodify_ok hmod
      obtain ⟨rfl, rfl⟩ := xfpure_ok h
      subst hs₄
      have hTe : eraseTy T' = forgetTy (.mk i k) := by
        obtain ⟨j, k'⟩ := T'
        simp only [HolType.kind] at hTk
        subst hTk
        cases k <;> simpa [eraseTy, forgetTy] using hKe
      refine ⟨⟨hx₃.g, ?_, hx₃.mF⟩, he₂.trans he₃, hTim, hTe⟩
      intro i' T'' hm' t' ht' hi'
      dsimp only at hm'
      rw [Std.HashMap.get?_insert] at hm'
      split at hm'
      · rename_i hii
        cases hm'
        have : t' = .mk i k :=
          tyImage_id_unique hs ht ht' (by simp only [HolType.id]; exact hi'.trans (eq_of_beq hii).symm)
        subst this
        exact ⟨hTim, hTe⟩
      · exact hx₃.mT i' T'' hm' t' ht' hi'

theorem xTyFKind_ok {s : Store} (hs : StoreOk s) : (k : TyKind) → ∀ {xs xs' : XFS} {K : TyKind},
    XFInv s xs → TyNodeOk s k → xTyFKind k xs = .ok K xs' →
      XFInv s xs' ∧ Ext xs.g xs'.g ∧ TyNodeOk xs'.g K ∧
        eraseTy (.mk 0 K) = forgetTy (.mk 0 k)
  | .var n, xs, xs', K, hx, _, h => by
    simp only [xTyFKind] at h
    obtain ⟨rfl, rfl⟩ := xfpure_ok h
    exact ⟨hx, Ext.refl _, trivial, rfl⟩
  | .op n p args, xs, xs', K, hx, hk, h => by
    simp only [xTyFKind] at h
    obtain ⟨As, s₁, hA, h⟩ := xfbind_ok h
    obtain ⟨hx₁, he₁, hAok, hAe⟩ := xTyFList_ok hs args hx hk.2 hA
    obtain ⟨rfl, rfl⟩ := xfpure_ok h
    exact ⟨hx₁, he₁, ⟨trivial, hAok⟩, by simp only [eraseTy, eraseTyKind, eraseTyProv, forgetTy, hAe]⟩

theorem xTyFList_ok {s : Store} (hs : StoreOk s) : (ts : List HolType) → ∀ {xs xs' : XFS}
    {Ts : List HolType}, XFInv s xs → (∀ a, a ∈ ts → tyImage s a) → xTyFList ts xs = .ok Ts xs' →
      XFInv s xs' ∧ Ext xs.g xs'.g ∧ (∀ a, a ∈ Ts → tyImage xs'.g a) ∧
        eraseTyList Ts = forgetTyList ts
  | [], xs, xs', Ts, hx, _, h => by
    simp only [xTyFList] at h
    obtain ⟨rfl, rfl⟩ := xfpure_ok h
    exact ⟨hx, Ext.refl _, fun _ h => absurd h List.not_mem_nil, rfl⟩
  | t :: ts, xs, xs', Ts, hx, hts, h => by
    simp only [xTyFList] at h
    obtain ⟨T, s₁, hT, h⟩ := xfbind_ok h
    obtain ⟨hx₁, he₁, hTok, hTe⟩ := xTyF_ok hs t hx (hts t List.mem_cons_self) hT
    obtain ⟨Ts', s₂, hTs, h⟩ := xfbind_ok h
    obtain ⟨hx₂, he₂, hTsok, hTse⟩ :=
      xTyFList_ok hs ts hx₁ (fun a ha => hts a (List.mem_cons_of_mem _ ha)) hTs
    obtain ⟨rfl, rfl⟩ := xfpure_ok h
    refine ⟨hx₂, he₁.trans he₂, fun a ha => ?_, by simp only [eraseTyList, forgetTyList, hTe, hTse]⟩
    rcases List.mem_cons.mp ha with rfl | ha
    · exact he₂.ty _ hTok
    · exact hTsok a ha
end

theorem xTmF_ok {s : Store} (hs : StoreOk s) : (t : Term) → ∀ {xs xs' : XFS} {T : Term},
    XFInv s xs → tmImage s t → xTmF t xs = .ok T xs' →
      XFInv s xs' ∧ Ext xs.g xs'.g ∧ tmImage xs'.g T ∧ eraseTm T = forgetAll t
  | .mk i k, xs, xs', T, hx, ht, h => by
    simp only [xTmF] at h
    obtain ⟨a, s₁, hg, h₀⟩ := xfbind_ok h
    obtain ⟨ha, hs1⟩ := xfget_ok hg
    rw [ha, hs1] at h₀
    clear h
    cases hm : xs.mF.get? i with
    | some T' =>
      simp only [hm] at h₀
      obtain ⟨rfl, rfl⟩ := xfpure_ok h₀
      exact ⟨hx, Ext.refl _, hx.mF i T' hm _ ht rfl⟩
    | none =>
      simp only [hm] at h₀
      obtain ⟨K, s₂, hK, h⟩ := xfbind_ok h₀
      have hnode := hs.tmOk _ ht
      simp only [Term.kind] at hnode
      have hKr : XFInv s s₂ ∧ Ext xs.g s₂.g ∧ TmNodeOk s₂.g K ∧
          eraseTm (.mk 0 K) = forgetAll (.mk i k) := by
        cases k with
        | const n p ty =>
          simp only [xTmFKind] at hK
          obtain ⟨TY, s₃, hTY, hK⟩ := xfbind_ok hK
          obtain ⟨hx₁, he₁, hTYok, hTYe⟩ := xTyF_ok hs ty hx hnode.2.1 hTY
          cases hpn : primPat n with
          | none =>
            rw [hpn] at hK
            obtain ⟨rfl, rfl⟩ := xfpure_ok hK
            exact ⟨hx₁, he₁, ⟨trivial, hTYok, instE_undef_of_none hpn⟩,
              by simp only [eraseTm, eraseTKind, eraseCProv, forgetAll, hTYe]⟩
          | some pat =>
            rw [hpn] at hK
            by_cases hm' : (tyMatchE pat (eraseTy TY) []).isSome = true
            · simp only [hm', ite_true] at hK
              obtain ⟨rfl, rfl⟩ := xfpure_ok hK
              refine ⟨hx₁, he₁, ⟨trivial, hTYok, ?_⟩,
                by simp only [eraseTm, eraseTKind, eraseCProv, forgetAll, hTYe]⟩
              obtain ⟨σ, hσ⟩ := Option.isSome_iff_exists.mp hm'
              simp only [InstE, genTyE, hpn]
              exact tyMatchE_inst hσ
            · simp only [hm', Bool.false_eq_true, ite_false] at hK
              cases hK
        | fvar n ty =>
          simp only [xTmFKind] at hK
          obtain ⟨TY, s₃, hTY, hK⟩ := xfbind_ok hK
          obtain ⟨hx₁, he₁, hTYok, hTYe⟩ := xTyF_ok hs ty hx hnode hTY
          obtain ⟨rfl, rfl⟩ := xfpure_ok hK
          exact ⟨hx₁, he₁, hTYok, by simp only [eraseTm, eraseTKind, forgetAll, hTYe]⟩
        | bvar j ty =>
          simp only [xTmFKind] at hK
          obtain ⟨TY, s₃, hTY, hK⟩ := xfbind_ok hK
          obtain ⟨hx₁, he₁, hTYok, hTYe⟩ := xTyF_ok hs ty hx hnode hTY
          obtain ⟨rfl, rfl⟩ := xfpure_ok hK
          exact ⟨hx₁, he₁, hTYok, by simp only [eraseTm, eraseTKind, forgetAll, hTYe]⟩
        | app f a ty =>
          simp only [xTmFKind] at hK
          obtain ⟨F, s₃, hF, hK⟩ := xfbind_ok hK
          obtain ⟨hx₁, he₁, hFok, hFe⟩ := xTmF_ok hs f hx hnode.1 hF
          obtain ⟨A, s₄, hA, hK⟩ := xfbind_ok hK
          obtain ⟨hx₂, he₂, hAok, hAe⟩ := xTmF_ok hs a hx₁ hnode.2.1 hA
          obtain ⟨TY, s₅, hTY, hK⟩ := xfbind_ok hK
          obtain ⟨hx₃, he₃, hTYok, hTYe⟩ := xTyF_ok hs ty hx₂ hnode.2.2 hTY
          obtain ⟨rfl, rfl⟩ := xfpure_ok hK
          exact ⟨hx₃, he₁.trans (he₂.trans he₃),
            ⟨he₃.tm _ (he₂.tm _ hFok), he₃.tm _ hAok, hTYok⟩,
            by simp only [eraseTm, eraseTKind, forgetAll, hFe, hAe, hTYe]⟩
        | abs b x ty =>
          simp only [xTmFKind] at hK
          obtain ⟨B, s₃, hB, hK⟩ := xfbind_ok hK
          obtain ⟨hx₁, he₁, hBok, hBe⟩ := xTyF_ok hs b hx hnode.1 hB
          obtain ⟨X, s₄, hX, hK⟩ := xfbind_ok hK
          obtain ⟨hx₂, he₂, hXok, hXe⟩ := xTmF_ok hs x hx₁ hnode.2.1 hX
          obtain ⟨TY, s₅, hTY, hK⟩ := xfbind_ok hK
          obtain ⟨hx₃, he₃, hTYok, hTYe⟩ := xTyF_ok hs ty hx₂ hnode.2.2 hTY
          obtain ⟨rfl, rfl⟩ := xfpure_ok hK
          exact ⟨hx₃, he₁.trans (he₂.trans he₃),
            ⟨he₃.ty _ (he₂.ty _ hBok), he₃.tm _ hXok, hTYok⟩,
            by simp only [eraseTm, eraseTKind, forgetAll, hBe, hXe, hTYe]⟩
      obtain ⟨hx₂, he₂, hKok, hKe⟩ := hKr
      obtain ⟨T', s₃, hT, h⟩ := xfbind_ok h
      obtain ⟨hx₃, he₃, hTim, hTk, hs₃⟩ := liftFG_internTm hx₂ hKok hT
      obtain ⟨u, s₄, hmod, h⟩ := xfbind_ok h
      have hs₄ := xfmodify_ok hmod
      obtain ⟨rfl, rfl⟩ := xfpure_ok h
      subst hs₄
      have hTe : eraseTm T' = forgetAll (.mk i k) := by
        obtain ⟨j, k'⟩ := T'
        simp only [Term.kind] at hTk
        subst hTk
        exact hKe
      refine ⟨⟨hx₃.g, hx₃.mT, ?_⟩, he₂.trans he₃, hTim, hTe⟩
      intro i' T'' hm' t' ht' hi'
      dsimp only at hm'
      rw [Std.HashMap.get?_insert] at hm'
      split at hm'
      · rename_i hii
        cases hm'
        have : t' = .mk i k :=
          hs.inv.tmUniq t' _ ht' ht (by simp only [Term.id]; exact hi'.trans (eq_of_beq hii).symm)
        subst this
        exact ⟨hTim, hTe⟩
      · exact hx₃.mF i' T'' hm' t' ht' hi'

/-! ## Computable free-variable collision check and boolean typing check -/

/-- Collect all `(name, ty.id, fty.id)` pairs for free variables of `t` (using the article's
memo table `mT` in `XFS` which already mapped every visited `ty.id` to its forgotten type in `g`). -/
def checkFvTm (mT : HashMap Nat HolType) (seen : HashMap (OTName × Nat) Nat) :
    Term → Option (HashMap (OTName × Nat) Nat)
  | .mk _ (.const _ _ _) => some seen
  | .mk _ (.bvar _ _) => some seen
  | .mk _ (.fvar n ty) =>
    match mT.get? ty.id with
    | none => none
    | some fty =>
      match seen.get? (n, fty.id) with
      | none => some (seen.insert (n, fty.id) ty.id)
      | some prevId => if prevId == ty.id then some seen else none
  | .mk _ (.app f a _) =>
    match checkFvTm mT seen f with
    | some s1 => checkFvTm mT s1 a
    | none => none
  | .mk _ (.abs _ x _) => checkFvTm mT seen x

def checkFvList (mT : HashMap Nat HolType) (seen : HashMap (OTName × Nat) Nat) :
    List Term → Option (HashMap (OTName × Nat) Nat)
  | [] => some seen
  | t :: ts =>
    match checkFvTm mT seen t with
    | some s1 => checkFvList mT s1 ts
    | none => none

theorem checkFvTm_ok {s : Store} (hs : StoreOk s) {xs : XFS} (hx : XFInv s xs) :
    (t : Term) → tmImage s t → ∀ {seen seen' : HashMap (OTName × Nat) Nat},
    checkFvTm xs.mT seen t = some seen' →
    (∀ k v, seen.get? k = some v → seen'.get? k = some v) ∧
    (∀ n ty, ¬ fvFree n ty t →
      ∃ fty, tyImage xs.g fty ∧ eraseTy fty = forgetTy ty ∧ seen'.get? (n, fty.id) = some ty.id)
  | .mk _ (.const _ _ _), _, seen, seen', h => by
    simp only [checkFvTm, Option.some.injEq] at h; subst h
    exact ⟨fun _ _ hv => hv, fun _ _ hf => absurd trivial hf⟩
  | .mk _ (.bvar _ _), _, seen, seen', h => by
    simp only [checkFvTm, Option.some.injEq] at h; subst h
    exact ⟨fun _ _ hv => hv, fun _ _ hf => absurd trivial hf⟩
  | .mk _ (.fvar n ty), ht, seen, seen', h => by
    have hty : tyImage s ty := hs.tmOk _ ht
    simp only [checkFvTm] at h
    cases hm : xs.mT.get? ty.id with
    | none => simp only [hm] at h; cases h
    | some fty =>
      simp only [hm] at h
      obtain ⟨hfty, hfe⟩ := hx.mT ty.id fty hm ty hty rfl
      cases hs' : seen.get? (n, fty.id) with
      | none =>
        simp only [hs', Option.some.injEq] at h; subst h
        refine ⟨fun k v hv => ?_, fun n' ty' hf => ?_⟩
        · rw [HashMap.get?_insert]
          split
          · rename_i hk
            rw [eq_of_beq hk] at hs'; rw [hs'] at hv; cases hv
          · exact hv
        · simp only [fvFree, leafAll] at hf
          obtain ⟨rfl, rfl⟩ := Classical.not_not.mp hf
          exact ⟨fty, hfty, hfe, by simp⟩
      | some prevId =>
        simp only [hs'] at h
        split at h
        · rename_i heq
          cases h
          refine ⟨fun _ _ hv => hv, fun n' ty' hf => ?_⟩
          simp only [fvFree, leafAll] at hf
          obtain ⟨rfl, rfl⟩ := Classical.not_not.mp hf
          exact ⟨fty, hfty, hfe, (eq_of_beq heq) ▸ hs'⟩
        · cases h
  | .mk _ (.app f a _), ht, seen, seen', h => by
    have hnode := hs.tmOk _ ht
    simp only [checkFvTm] at h
    cases h1 : checkFvTm xs.mT seen f with
    | none => simp only [h1] at h; cases h
    | some s1 =>
      simp only [h1] at h
      obtain ⟨hm1, hf1⟩ := checkFvTm_ok hs hx f hnode.1 h1
      obtain ⟨hm2, hf2⟩ := checkFvTm_ok hs hx a hnode.2.1 h
      refine ⟨fun k v hv => hm2 k v (hm1 k v hv), fun n ty hf => ?_⟩
      by_cases h1f : fvFree n ty f
      · exact hf2 n ty (fun h2f => hf ⟨h1f, h2f⟩)
      · obtain ⟨fty, hfty, hfe, hg⟩ := hf1 n ty h1f
        exact ⟨fty, hfty, hfe, hm2 _ _ hg⟩
  | .mk _ (.abs _ x _), ht, seen, seen', h => by
    have hnode := hs.tmOk _ ht
    obtain ⟨hm, hfx⟩ := checkFvTm_ok hs hx x hnode.2.1 h
    exact ⟨hm, fun n ty hf => hfx n ty (fun h1 => hf ⟨trivial, h1⟩)⟩

theorem checkFvList_ok {s : Store} (hs : StoreOk s) {xs : XFS} (hx : XFInv s xs) :
    (ts : List Term) → (∀ t, t ∈ ts → tmImage s t) →
    ∀ {seen seen' : HashMap (OTName × Nat) Nat}, checkFvList xs.mT seen ts = some seen' →
    (∀ k v, seen.get? k = some v → seen'.get? k = some v) ∧
    (∀ t, t ∈ ts → ∀ n ty, ¬ fvFree n ty t →
      ∃ fty, tyImage xs.g fty ∧ eraseTy fty = forgetTy ty ∧ seen'.get? (n, fty.id) = some ty.id)
  | [], _, seen, seen', h => by
    simp only [checkFvList, Option.some.injEq] at h; subst h
    exact ⟨fun _ _ hv => hv, fun _ hm => absurd hm List.not_mem_nil⟩
  | t :: ts, hts, seen, seen', h => by
    simp only [checkFvList] at h
    cases h1 : checkFvTm xs.mT seen t with
    | none => simp only [h1] at h; cases h
    | some s1 =>
      simp only [h1] at h
      obtain ⟨hm1, hf1⟩ := checkFvTm_ok hs hx t (hts t List.mem_cons_self) h1
      obtain ⟨hm2, hf2⟩ := checkFvList_ok hs hx ts (fun x hx' => hts x (List.mem_cons_of_mem _ hx')) h
      refine ⟨fun k v hv => hm2 k v (hm1 k v hv), fun x hx' n ty hf => ?_⟩
      rcases List.mem_cons.mp hx' with rfl | hx'
      · obtain ⟨fty, hfty, hfe, hg⟩ := hf1 n ty hf
        exact ⟨fty, hfty, hfe, hm2 _ _ hg⟩
      · exact hf2 x hx' n ty hf

theorem fvFree_eraseTm_exists {n : OTName} {tyE : HolType} :
    (t : Term) → ¬ fvFree n tyE (eraseTm t) →
    ∃ ty, eraseTy ty = tyE ∧ ¬ fvFree n ty t
  | .mk _ (.const _ _ _), h => absurd trivial h
  | .mk _ (.bvar _ _), h => absurd trivial h
  | .mk _ (.fvar n' ty), h => by
    simp only [eraseTm, eraseTKind, fvFree, leafAll] at h
    obtain ⟨hn, hty⟩ := Classical.not_not.mp h
    exact ⟨ty, hty, fun hf => hf ⟨hn, rfl⟩⟩
  | .mk _ (.app f a _), h => by
    by_cases h1 : fvFree n tyE (eraseTm f)
    · obtain ⟨ty, he, hf⟩ := fvFree_eraseTm_exists a (fun h2 => h ⟨h1, h2⟩)
      exact ⟨ty, he, fun h' => hf h'.2⟩
    · obtain ⟨ty, he, hf⟩ := fvFree_eraseTm_exists f h1
      exact ⟨ty, he, fun h' => hf h'.1⟩
  | .mk _ (.abs _ x _), h => by
    simp only [eraseTm, eraseTKind, fvFree, leafAll, true_and] at h
    obtain ⟨ty, he, hf⟩ := fvFree_eraseTm_exists x h
    exact ⟨ty, he, fun h' => hf h'.2⟩

theorem fvFree_tyImage {s : Store} (hs : StoreOk s) :
    (u : Term) → tmImage s u → ∀ n ty, ¬ fvFree n ty u → tyImage s ty
  | .mk _ (.const _ _ _), _, _, _, h => absurd trivial h
  | .mk _ (.bvar _ _), _, _, _, h => absurd trivial h
  | .mk _ (.fvar _ _), hu, _, _, hf => by
    simp only [fvFree, leafAll] at hf
    obtain ⟨rfl, rfl⟩ := Classical.not_not.mp hf
    exact hs.tmOk _ hu
  | .mk _ (.app f a _), hu, n, ty, hf => by
    have hn := hs.tmOk _ hu
    by_cases h1 : fvFree n ty f
    · exact fvFree_tyImage hs a hn.2.1 n ty (fun h2 => hf ⟨h1, h2⟩)
    · exact fvFree_tyImage hs f hn.1 n ty h1
  | .mk _ (.abs _ x _), hu, n, ty, hf =>
    fvFree_tyImage hs x (hs.tmOk _ hu).2.1 n ty (fun h1 => hf ⟨trivial, h1⟩)

/-- Soundness of `checkFvList`: when it succeeds on `ts`, `ts.map eraseTm` has `NoFvCollision`. -/
theorem checkFvList_sound {s : Store} (hs : StoreOk s) {xs : XFS} (hx : XFInv s xs)
    {ts : List Term} (hts : ∀ t, t ∈ ts → tmImage s t) {seen' : HashMap (OTName × Nat) Nat}
    (h : checkFvList xs.mT {} ts = some seen') : NoFvCollision (ts.map eraseTm) := by
  obtain ⟨_, hmem⟩ := checkFvList_ok hs hx ts hts h
  intro n tyE₁ tyE₂ ⟨t₁, ht₁, hf₁⟩ ⟨t₂, ht₂, hf₂⟩ hfg
  obtain ⟨u₁, hu₁, rfl⟩ := List.mem_map.mp ht₁
  obtain ⟨u₂, hu₂, rfl⟩ := List.mem_map.mp ht₂
  obtain ⟨ty₁, rfl, hnf₁⟩ := fvFree_eraseTm_exists u₁ hf₁
  obtain ⟨ty₂, rfl, hnf₂⟩ := fvFree_eraseTm_exists u₂ hf₂
  obtain ⟨fty₁, hfty₁, hfe₁, hg₁⟩ := hmem u₁ hu₁ n ty₁ hnf₁
  obtain ⟨fty₂, hfty₂, hfe₂, hg₂⟩ := hmem u₂ hu₂ n ty₂ hnf₂
  rw [forgetTy_eraseTy, forgetTy_eraseTy] at hfg
  have hfid : fty₁.id = fty₂.id :=
    (tyId_eq_iff hx.g hfty₁ hfty₂).mpr (hfe₁.trans (hfg.trans hfe₂.symm))
  rw [hfid] at hg₁
  have htid : ty₁.id = ty₂.id := Option.some.inj (hg₁.symm.trans hg₂)
  exact (tyId_eq_iff hs (fvFree_tyImage hs u₁ (hts u₁ hu₁) n ty₁ hnf₁)
    (fvFree_tyImage hs u₂ (hts u₂ hu₂) n ty₂ hnf₂)).mp htid

/-- Computable well-typedness check on interned terms in `s` (checking `Wt Γ (eraseTm t) (eraseTy ty)`). -/
def isBoolTyG : HolType → Bool
  | .mk _ (.op n .undef []) => n == boolName
  | _ => false

theorem isBoolTyG_sound {ty : HolType} (h : isBoolTyG ty = true) : eraseTy ty = boolAt 0 := by
  cases ty with
  | mk _ k =>
    cases k with
    | var _ => simp [isBoolTyG] at h
    | op n p args =>
      cases p with
      | «def» _ _ => simp [isBoolTyG] at h
      | undef =>
        cases args with
        | cons _ _ => simp [isBoolTyG] at h
        | nil =>
          simp only [isBoolTyG, beq_iff_eq] at h
          subst h; rfl

def isArrowTyG (ty dom cod : HolType) : Bool :=
  match ty with
  | .mk _ (.op n .undef [a, b]) => n == arrowName && a.id == dom.id && b.id == cod.id
  | _ => false

theorem isArrowTyG_sound {s : Store} (hs : StoreOk s) {ty dom cod : HolType}
    (hty : tyImage s ty) (hd : tyImage s dom) (hc : tyImage s cod)
    (h : isArrowTyG ty dom cod = true) :
    eraseTy ty = arrowAt 0 (eraseTy dom) (eraseTy cod) := by
  have hk := hs.tyOk _ hty
  cases ty with
  | mk _ k =>
    cases k with
    | var _ => simp [isArrowTyG] at h
    | op n p args =>
      cases p with
      | «def» _ _ => simp [isArrowTyG] at h
      | undef =>
        cases args with
        | nil => simp [isArrowTyG] at h
        | cons a rest =>
          cases rest with
          | nil => simp [isArrowTyG] at h
          | cons b rest2 =>
            cases rest2 with
            | cons _ _ => simp [isArrowTyG] at h
            | nil =>
              simp only [isArrowTyG, Bool.and_eq_true, beq_iff_eq] at h
              obtain ⟨⟨rfl, ha⟩, hb⟩ := h
              have ha' := (tyId_eq_iff hs (hk.2 a (by simp)) hd).mp ha
              have hb' := (tyId_eq_iff hs (hk.2 b (by simp)) hc).mp hb
              simp [eraseTy, eraseTyKind, eraseTyProv, eraseTyList, arrowAt, ha', hb']

/-- Check `Wt Γ (eraseTm t) (eraseTy t.typeOf)` for an interned term `t` in `s`. -/
def wtCheckS : List HolType → Term → Bool
  | Γ, .mk _ (.bvar i ty) =>
    match Γ[i]? with
    | some gty => gty.id == ty.id
    | none => false
  | _, .mk _ (.fvar _ _) => true
  | _, .mk _ (.const _ _ _) => true
  | Γ, .mk _ (.app f a ty) =>
    isArrowTyG f.typeOf a.typeOf ty && wtCheckS Γ f && wtCheckS Γ a
  | Γ, .mk _ (.abs b x ty) =>
    isArrowTyG ty b x.typeOf && wtCheckS (b :: Γ) x

theorem wtCheckS_sound {s : Store} (hs : StoreOk s) :
    (t : Term) → tmImage s t → ∀ (Γ : List HolType), (∀ g, g ∈ Γ → tyImage s g) →
    wtCheckS Γ t = true → Nonempty (Wt (Γ.map eraseTy) (eraseTm t) (eraseTy t.typeOf))
  | .mk _ (.bvar i ty), ht, Γ, hΓ, h => by
    have hty : tyImage s ty := hs.tmOk _ ht
    simp only [wtCheckS] at h
    cases hg : Γ[i]? with
    | none => rw [hg] at h; cases h
    | some gty =>
      rw [hg, beq_iff_eq] at h
      have heq := (tyId_eq_iff hs (hΓ gty (List.mem_of_getElem? hg)) hty).mp h
      exact ⟨Wt.bvar (Γ.map eraseTy) i (eraseTy ty) 0 (by simp [List.getElem?_map, hg, heq])⟩
  | .mk _ (.fvar n ty), _, Γ, _, _ => ⟨Wt.fvar (Γ.map eraseTy) n (eraseTy ty) 0⟩
  | .mk _ (.const n p ty), _, Γ, _, _ => ⟨Wt.const (Γ.map eraseTy) n (eraseCProv p) (eraseTy ty) 0⟩
  | .mk _ (.app f a ty), ht, Γ, hΓ, h => by
    have hnode := hs.tmOk _ ht
    simp only [wtCheckS, Bool.and_eq_true] at h
    obtain ⟨⟨harr, hf⟩, ha⟩ := h
    obtain ⟨wf⟩ := wtCheckS_sound hs f hnode.1 Γ hΓ hf
    obtain ⟨wa⟩ := wtCheckS_sound hs a hnode.2.1 Γ hΓ ha
    have he := isArrowTyG_sound hs (typeOf_image hs hnode.1) (typeOf_image hs hnode.2.1) hnode.2.2 harr
    exact ⟨Wt.app (Γ.map eraseTy) _ _ (eraseTy a.typeOf) (eraseTy ty) 0 0 (he ▸ wf) wa⟩
  | .mk _ (.abs b x ty), ht, Γ, hΓ, h => by
    have hnode := hs.tmOk _ ht
    simp only [wtCheckS, Bool.and_eq_true] at h
    obtain ⟨harr, hx⟩ := h
    have hΓ' : ∀ g, g ∈ b :: Γ → tyImage s g := fun g hg => by
      rcases List.mem_cons.mp hg with rfl | hg; exact hnode.1; exact hΓ g hg
    obtain ⟨wx⟩ := wtCheckS_sound hs x hnode.2.1 (b :: Γ) hΓ' hx
    have he := isArrowTyG_sound hs hnode.2.2 hnode.1 (typeOf_image hs hnode.2.1) harr
    refine ⟨?_⟩
    simp only [eraseTm, eraseTKind, Term.typeOf, he]
    exact Wt.abs (Γ.map eraseTy) _ (eraseTy b) (eraseTy x.typeOf) 0 0 wx

def isBoolTermS (t : Term) : Bool :=
  isBoolTyG t.typeOf && wtCheckS [] t

theorem isBoolTermS_sound {s : Store} (hs : StoreOk s) {t : Term} (ht : tmImage s t)
    (h : isBoolTermS t = true) : IsBool (eraseTm t) := by
  simp only [isBoolTermS, Bool.and_eq_true] at h
  obtain ⟨w⟩ := wtCheckS_sound hs t ht [] (fun _ hm => absurd hm List.not_mem_nil) h.2
  rw [isBoolTyG_sound h.1] at w
  exact ⟨w⟩

/-! ## Transferring axioms, definitions (including nested `wdefs`), and exports -/

structure XFAx where
  ax : Ax
  c : Term
  hs : List Term

def XFAxOk (_s g : Store) (x : XFAx) : Prop :=
  tmImage g x.c ∧ eraseTm x.c = forgetAll x.ax.concl ∧
  x.hs.length = x.ax.hyps.length ∧
  (∀ p, p ∈ x.hs.zip x.ax.hyps → tmImage g p.1 ∧ eraseTm p.1 = forgetAll p.2) ∧
  NoFvCollision (eraseTm x.ax.concl :: x.ax.hyps.map eraseTm) ∧
  IsBool (eraseTm x.ax.concl) ∧ (∀ h, h ∈ x.ax.hyps.map eraseTm → IsBool h)

theorem XFAxOk.mono {s g g' : Store} (h : Ext g g') {x : XFAx} (hx : XFAxOk s g x) :
    XFAxOk s g' x :=
  ⟨h.tm _ hx.1, hx.2.1, hx.2.2.1,
    fun p hp => let r := hx.2.2.2.1 p hp; ⟨h.tm _ r.1, r.2⟩,
    hx.2.2.2.2⟩

inductive XFDef where
  | cdef (n : OTName) (rhs : Term) (orig : DefTag)
  | tdef (tn a r : OTName) (vs : List String) (pred : Term) (wdefs : List XFDef) (orig : DefTag)

def XFDef.orig : XFDef → DefTag
  | .cdef _ _ o => o
  | .tdef _ _ _ _ _ _ o => o

def XFDefOk (s g : Store) : XFDef → Prop
  | .cdef n rhs orig =>
    ∃ origRhs, orig = .cdef n origRhs ∧ DefOk s orig ∧ tmImage g rhs ∧ eraseTm rhs = forgetAll origRhs
  | .tdef tn a r vs pred wdefs orig =>
    ∃ origPred wit waxs origWdefs,
      orig = .tdef tn a r vs origPred wit waxs origWdefs ∧
      DefOk s orig ∧ tmImage g pred ∧ eraseTm pred = forgetAll origPred ∧
      wdefs.map XFDef.orig = origWdefs ∧
      ∀ d, d ∈ wdefs → XFDefOk s g d

theorem XFDefOk.mono {s g g' : Store} (h : Ext g g') : {x : XFDef} → XFDefOk s g x → XFDefOk s g' x
  | .cdef _ _ _, hx => by
    simp only [XFDefOk] at hx ⊢
    obtain ⟨o, ho, hd, hi, he⟩ := hx
    exact ⟨o, ho, hd, h.tm _ hi, he⟩
  | .tdef _ _ _ _ _ wdefs _, hx => by
    simp only [XFDefOk] at hx ⊢
    obtain ⟨op, wit, waxs, ow, ho, hd, hi, he, hm, hw⟩ := hx
    exact ⟨op, wit, waxs, ow, ho, hd, h.tm _ hi, he, hm, fun d hd' => XFDefOk.mono h (hw d hd')⟩

structure XFThm where
  th : Thm
  c : Term
  hs : List Term
  axs : List XFAx
  defs : List XFDef

def XFThmOk (s g : Store) (x : XFThm) : Prop :=
  tmImage g x.c ∧ eraseTm x.c = forgetAll x.th.concl ∧
  x.hs.length = x.th.hyps.length ∧
  (∀ p, p ∈ x.hs.zip x.th.hyps → tmImage g p.1 ∧ eraseTm p.1 = forgetAll p.2) ∧
  x.axs.map XFAx.ax = x.th.axioms ∧
  x.defs.map XFDef.orig = x.th.defs ∧
  (∀ a, a ∈ x.axs → XFAxOk s g a) ∧
  (∀ d, d ∈ x.defs → XFDefOk s g d)

theorem XFThmOk.mono {s g g' : Store} (h : Ext g g') {x : XFThm} (hx : XFThmOk s g x) :
    XFThmOk s g' x :=
  ⟨h.tm _ hx.1, hx.2.1, hx.2.2.1,
    fun p hp => let r := hx.2.2.2.1 p hp; ⟨h.tm _ r.1, r.2⟩,
    hx.2.2.2.2.1, hx.2.2.2.2.2.1,
    fun a ha => (hx.2.2.2.2.2.2.1 a ha).mono h,
    fun d hd => (hx.2.2.2.2.2.2.2 d hd).mono h⟩

def xfMap {α β : Type} (f : α → XFM β) : List α → XFM (List β)
  | [] => return []
  | a :: as => return (← f a) :: (← xfMap f as)

theorem xfMap_ok {s : Store} {α β : Type} {f : α → XFM β} {P : α → Prop} {Q : Store → β → Prop}
    {proj : β → α} (hQ : ∀ {g g' : Store} {b : β}, Ext g g' → Q g b → Q g' b)
    (hf : ∀ a, P a → ∀ {xs xs' : XFS} {b : β}, XFInv s xs → f a xs = .ok b xs' →
      XFInv s xs' ∧ Ext xs.g xs'.g ∧ Q xs'.g b ∧ proj b = a) :
    ∀ (l : List α), (∀ a, a ∈ l → P a) → ∀ {xs xs' : XFS} {l' : List β}, XFInv s xs →
      xfMap f l xs = .ok l' xs' →
        XFInv s xs' ∧ Ext xs.g xs'.g ∧ (∀ b, b ∈ l' → Q xs'.g b) ∧ l'.map proj = l
  | [], _, xs, xs', l', hx, h => by
    simp only [xfMap] at h
    obtain ⟨rfl, rfl⟩ := xfpure_ok h
    exact ⟨hx, Ext.refl _, fun _ h => absurd h List.not_mem_nil, rfl⟩
  | a :: as, hP, xs, xs', l', hx, h => by
    simp only [xfMap] at h
    obtain ⟨b, s₁, hb, h⟩ := xfbind_ok h
    obtain ⟨hx₁, he₁, hQb, hpb⟩ := hf a (hP a List.mem_cons_self) hx hb
    obtain ⟨bs, s₂, hbs, h⟩ := xfbind_ok h
    obtain ⟨hx₂, he₂, hQbs, hpbs⟩ :=
      xfMap_ok (Q := Q) (proj := proj) (P := P) hQ hf as
        (fun a' ha' => hP a' (List.mem_cons_of_mem _ ha')) hx₁ hbs
    obtain ⟨rfl, rfl⟩ := xfpure_ok h
    refine ⟨hx₂, he₁.trans he₂, fun b' hb' => ?_, by simp only [List.map_cons, hpb, hpbs]⟩
    rcases List.mem_cons.mp hb' with rfl | hb'
    · exact hQ he₂ hQb
    · exact hQbs b' hb'

theorem xfMap_tmF_ok {s : Store} (hs : StoreOk s) : (ts : List Term) →
    (∀ t, t ∈ ts → tmImage s t) → ∀ {xs xs' : XFS} {Ts : List Term}, XFInv s xs →
    xfMap xTmF ts xs = .ok Ts xs' →
      XFInv s xs' ∧ Ext xs.g xs'.g ∧ Ts.length = ts.length ∧
      ∀ p, p ∈ Ts.zip ts → tmImage xs'.g p.1 ∧ eraseTm p.1 = forgetAll p.2
  | [], _, xs, xs', Ts, hx, h => by
    simp only [xfMap] at h
    obtain ⟨rfl, rfl⟩ := xfpure_ok h
    exact ⟨hx, Ext.refl _, rfl, fun _ hp => by cases hp⟩
  | t :: ts, hts, xs, xs', Ts, hx, h => by
    simp only [xfMap] at h
    obtain ⟨T, s₁, hT, h⟩ := xfbind_ok h
    obtain ⟨hx₁, he₁, hTok, hTe⟩ := xTmF_ok hs t hx (hts t List.mem_cons_self) hT
    obtain ⟨Ts', s₂, hTs, h⟩ := xfbind_ok h
    obtain ⟨hx₂, he₂, hlen, hz⟩ :=
      xfMap_tmF_ok hs ts (fun x hx' => hts x (List.mem_cons_of_mem _ hx')) hx₁ hTs
    obtain ⟨rfl, rfl⟩ := xfpure_ok h
    refine ⟨hx₂, he₁.trans he₂, by simp [hlen], fun p hp => ?_⟩
    simp only [List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact ⟨he₂.tm _ hTok, hTe⟩
    · exact hz p hp

def xfAx (a : Ax) : XFM XFAx := do
  let c ← xTmF a.concl
  let hs ← xfMap xTmF a.hyps
  let st ← get
  if (checkFvList st.mT {} (a.concl :: a.hyps)).isNone then
    throw "an axiom has two free variables of the same name differing only in type provenance"
  else if !(isBoolTermS a.concl && a.hyps.all isBoolTermS) then
    throw "an axiom is not a well-typed boolean sequent"
  else
    return ⟨a, c, hs⟩

theorem xfAx_ok {s : Store} (hs : StoreOk s) (a : Ax) (ha : AxOk s a) {xs xs' : XFS} {x : XFAx}
    (hx : XFInv s xs) (h : xfAx a xs = .ok x xs') :
    XFInv s xs' ∧ Ext xs.g xs'.g ∧ XFAxOk s xs'.g x ∧ x.ax = a := by
  simp only [xfAx] at h
  obtain ⟨c, s₁, hc, h⟩ := xfbind_ok h
  obtain ⟨hx₁, he₁, hcok, hce⟩ := xTmF_ok hs a.concl hx ha.1 hc
  obtain ⟨hl, s₂, hhl, h⟩ := xfbind_ok h
  obtain ⟨hx₂, he₂, hlen, hz⟩ := xfMap_tmF_ok hs a.hyps ha.2 hx₁ hhl
  obtain ⟨st, s₃, hget, h⟩ := xfbind_ok h
  obtain ⟨hst, hs3⟩ := xfget_ok hget
  rw [hst, hs3] at h
  by_cases hfv : (checkFvList s₂.mT {} (a.concl :: a.hyps)).isNone = true
  · simp only [hfv, ite_true] at h
    exact absurd h (by simp [throw, throwThe, MonadExceptOf.throw, EStateM.throw])
  simp only [hfv, Bool.false_eq_true, ite_false] at h
  by_cases hbt : (!(isBoolTermS a.concl && a.hyps.all isBoolTermS)) = true
  · simp only [hbt, ite_true] at h
    exact absurd h (by simp [throw, throwThe, MonadExceptOf.throw, EStateM.throw])
  simp only [hbt, Bool.false_eq_true, ite_false] at h
  obtain ⟨rfl, rfl⟩ := xfpure_ok h
  have hsome : (checkFvList s₂.mT {} (a.concl :: a.hyps)).isSome = true := by
    cases hc' : checkFvList s₂.mT {} (a.concl :: a.hyps) with
    | none => simp [hc'] at hfv
    | some _ => rfl
  obtain ⟨seen', hseen⟩ := Option.isSome_iff_exists.mp hsome
  have hnc : NoFvCollision (eraseTm a.concl :: a.hyps.map eraseTm) := by
    have hts : ∀ t, t ∈ a.concl :: a.hyps → tmImage s t := fun t ht => by
      rcases List.mem_cons.mp ht with rfl | ht; exact ha.1; exact ha.2 t ht
    simpa [List.map_cons] using checkFvList_sound hs hx₂ hts hseen
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff] at hbt
  have hbt' : isBoolTermS a.concl = true ∧ a.hyps.all isBoolTermS = true := by
    cases h1 : isBoolTermS a.concl <;> cases h2 : a.hyps.all isBoolTermS <;> simp_all
  refine ⟨hx₂, he₁.trans he₂,
    ⟨he₂.tm _ hcok, hce, hlen, hz, hnc,
      isBoolTermS_sound hs ha.1 hbt'.1, fun y hy => ?_⟩, rfl⟩
  obtain ⟨z, hz', rfl⟩ := List.mem_map.mp hy
  exact isBoolTermS_sound hs (ha.2 z hz') (List.all_eq_true.mp hbt'.2 z hz')

mutual
def xfDef : DefTag → XFM XFDef
  | d@(.cdef n rhs) => return .cdef n (← xTmF rhs) d
  | d@(.tdef tn a r vs pred _ _ wdefs) => do
    let p ← xTmF pred
    let wd ← xfDefList wdefs
    return .tdef tn a r vs p wd d

def xfDefList : List DefTag → XFM (List XFDef)
  | [] => return []
  | d :: ds => return (← xfDef d) :: (← xfDefList ds)
end

mutual
theorem xfDef_ok {s : Store} (hs : StoreOk s) : (d : DefTag) → DefOk s d →
    ∀ {xs xs' : XFS} {x : XFDef}, XFInv s xs → xfDef d xs = .ok x xs' →
      XFInv s xs' ∧ Ext xs.g xs'.g ∧ XFDefOk s xs'.g x ∧ x.orig = d
  | .cdef n rhs, hd, xs, xs', x, hx, h => by
    simp only [xfDef] at h
    obtain ⟨R, s₁, hR, h⟩ := xfbind_ok h
    obtain ⟨hx₁, he₁, hRok, hRe⟩ := xTmF_ok hs rhs hx hd.cdef_inv.1 hR
    obtain ⟨rfl, rfl⟩ := xfpure_ok h
    refine ⟨hx₁, he₁, ?_, rfl⟩
    simp only [XFDefOk]
    exact ⟨rhs, rfl, hd, hRok, hRe⟩
  | .tdef tn a r vs pred wit waxs wdefs, hd, xs, xs', x, hx, h => by
    simp only [xfDef] at h
    obtain ⟨P, s₁, hP, h⟩ := xfbind_ok h
    obtain ⟨hx₁, he₁, hPok, hPe⟩ := xTmF_ok hs pred hx hd.tdef_inv.1 hP
    obtain ⟨wd, s₂, hwd, h⟩ := xfbind_ok h
    obtain ⟨hx₂, he₂, hwdok, hwdm⟩ := xfDefList_ok hs wdefs hd.tdef_inv.2.2.2.2.1 hx₁ hwd
    obtain ⟨rfl, rfl⟩ := xfpure_ok h
    refine ⟨hx₂, he₁.trans he₂, ?_, rfl⟩
    simp only [XFDefOk]
    exact ⟨pred, wit, waxs, wdefs, rfl, hd, he₂.tm _ hPok, hPe, hwdm, hwdok⟩

theorem xfDefList_ok {s : Store} (hs : StoreOk s) : (ds : List DefTag) →
    (∀ d, d ∈ ds → DefOk s d) → ∀ {xs xs' : XFS} {xsD : List XFDef}, XFInv s xs →
    xfDefList ds xs = .ok xsD xs' →
      XFInv s xs' ∧ Ext xs.g xs'.g ∧ (∀ x, x ∈ xsD → XFDefOk s xs'.g x) ∧
        xsD.map XFDef.orig = ds
  | [], _, xs, xs', xsD, hx, h => by
    simp only [xfDefList] at h
    obtain ⟨rfl, rfl⟩ := xfpure_ok h
    exact ⟨hx, Ext.refl _, fun _ hm => absurd hm List.not_mem_nil, rfl⟩
  | d :: ds, hds, xs, xs', xsD, hx, h => by
    simp only [xfDefList] at h
    obtain ⟨x, s₁, hx1, h⟩ := xfbind_ok h
    obtain ⟨hx₁, he₁, hxok, hxo⟩ := xfDef_ok hs d (hds d List.mem_cons_self) hx hx1
    obtain ⟨xs', s₂, hxs', h⟩ := xfbind_ok h
    obtain ⟨hx₂, he₂, hxsok, hxsm⟩ :=
      xfDefList_ok hs ds (fun d' hd' => hds d' (List.mem_cons_of_mem _ hd')) hx₁ hxs'
    obtain ⟨rfl, rfl⟩ := xfpure_ok h
    refine ⟨hx₂, he₁.trans he₂, fun y hy => ?_, by simp only [List.map_cons, hxo, hxsm]⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hxok.mono he₂
    · exact hxsok y hy
end

def xfThm (th : Thm) : XFM XFThm := do
  let c ← xTmF th.concl
  let hs ← xfMap xTmF th.hyps
  let axs ← xfMap xfAx th.axioms
  let defs ← xfDefList th.defs
  return ⟨th, c, hs, axs, defs⟩

theorem xfThm_ok {s : Store} (hs : StoreOk s) (th : Thm) (hth : ThmOk s th)
    {xs xs' : XFS} {x : XFThm} (hx : XFInv s xs) (h : xfThm th xs = .ok x xs') :
    XFInv s xs' ∧ Ext xs.g xs'.g ∧ XFThmOk s xs'.g x ∧ x.th = th := by
  simp only [xfThm] at h
  obtain ⟨c, s₁, hc, h⟩ := xfbind_ok h
  obtain ⟨hx₁, he₁, hcok, hce⟩ := xTmF_ok hs th.concl hx hth.concl hc
  obtain ⟨hl, s₂, hhl, h⟩ := xfbind_ok h
  obtain ⟨hx₂, he₂, hlen, hz⟩ := xfMap_tmF_ok hs th.hyps hth.hyps hx₁ hhl
  obtain ⟨al, s₃, hal, h⟩ := xfbind_ok h
  obtain ⟨hx₃, he₃, halok, halo⟩ := xfMap_ok (Q := XFAxOk s) (proj := XFAx.ax) (P := AxOk s)
    (fun he hq => XFAxOk.mono he hq) (fun a ha _ _ _ hx h => xfAx_ok hs a ha hx h)
    th.axioms hth.axs hx₂ hal
  obtain ⟨dl, s₄, hdl, h⟩ := xfbind_ok h
  obtain ⟨hx₄, he₄, hdlok, hdlo⟩ := xfDefList_ok hs th.defs hth.defs hx₃ hdl
  obtain ⟨rfl, rfl⟩ := xfpure_ok h
  have e₂₄ := he₃.trans he₄
  exact ⟨hx₄, he₁.trans (he₂.trans e₂₄),
    ⟨(he₂.trans e₂₄).tm _ hcok, hce, hlen,
      fun p hp => let r := hz p hp; ⟨e₂₄.tm _ r.1, r.2⟩,
      halo, hdlo, fun a ha => (halok a ha).mono he₄, hdlok⟩, rfl⟩

def xfReport (r : Report) : XFM (List XFThm) := do
  modify fun xs => { xs with mT := {}, mF := {} }
  xfMap xfThm r.exports

theorem xfReport_ok {r : Report} {s : Store} (hs : StoreOk s)
    (hr : ∀ th, th ∈ r.exports → ThmOk s th) {xs xs' : XFS} {l : List XFThm}
    (hg : StoreOk xs.g) (h : xfReport r xs = .ok l xs') :
    StoreOk xs'.g ∧ Ext xs.g xs'.g ∧ (∀ x, x ∈ l → XFThmOk s xs'.g x) ∧
      l.map XFThm.th = r.exports := by
  simp only [xfReport] at h
  obtain ⟨u, s₁, hm, h⟩ := xfbind_ok h
  have h₁ := xfmodify_ok hm
  subst h₁
  have hx : XFInv s { xs with mT := {}, mF := {} } :=
    ⟨hg, fun _ _ hm => by simp at hm, fun _ _ hm => by simp at hm⟩
  obtain ⟨hx', he, hok, ho⟩ := xfMap_ok (Q := XFThmOk s) (proj := XFThm.th) (P := ThmOk s)
    (fun he hq => XFThmOk.mono he hq) (fun th hth _ _ _ hx h => xfThm_ok hs th hth hx h)
    r.exports hr hx h
  exact ⟨hx'.g, he, hok, ho⟩

def xfReports : List Report → XFM (List (List XFThm))
  | [] => return []
  | r :: rs => return (← xfReport r) :: (← xfReports rs)

theorem xfReports_ok : (rs : List Report) →
    (∀ r, r ∈ rs → ∃ s, StoreOk s ∧ ∀ th, th ∈ r.exports → ThmOk s th) →
    ∀ {xs xs' : XFS} {ls : List (List XFThm)}, StoreOk xs.g → xfReports rs xs = .ok ls xs' →
      StoreOk xs'.g ∧ Ext xs.g xs'.g ∧
      (∀ l, l ∈ ls → ∃ s, StoreOk s ∧ ∀ x, x ∈ l → XFThmOk s xs'.g x) ∧
      ls.map (List.map XFThm.th) = rs.map Report.exports
  | [], _, xs, xs', ls, hg, h => by
    simp only [xfReports] at h
    obtain ⟨rfl, rfl⟩ := xfpure_ok h
    exact ⟨hg, Ext.refl _, fun _ h => absurd h List.not_mem_nil, rfl⟩
  | r :: rs, hrs, xs, xs', ls, hg, h => by
    simp only [xfReports] at h
    obtain ⟨l, s₁, hl, h⟩ := xfbind_ok h
    obtain ⟨s, hs, hr⟩ := hrs r List.mem_cons_self
    obtain ⟨hg₁, he₁, hlok, hlo⟩ := xfReport_ok hs hr hg hl
    obtain ⟨ls', s₂, hls, h⟩ := xfbind_ok h
    obtain ⟨hg₂, he₂, hlsok, hlso⟩ :=
      xfReports_ok rs (fun r' hr' => hrs r' (List.mem_cons_of_mem _ hr')) hg₁ hls
    obtain ⟨rfl, rfl⟩ := xfpure_ok h
    refine ⟨hg₂, he₁.trans he₂, fun l' hl' => ?_, by simp only [List.map_cons, hlo, hlso]⟩
    rcases List.mem_cons.mp hl' with rfl | hl'
    · exact ⟨s, hs, fun x hx => (hlok x hx).mono he₂⟩
    · exact hlsok l' hl'

/-! ## Unified DAG entries in the shared store -/

inductive LinkDefX where
  | cdef (name : OTName) (rhs : Term)
  | tdef (tname absN repN : OTName) (vs : List String) (pred : Term)

def LinkDefX.erase : LinkDefX → LinkDef
  | .cdef n r => .cdef n (eraseTm r)
  | .tdef tn a r vs p => .tdef tn a r vs (eraseTm p)

def eLD (Dx : List LinkDefX) : List LinkDef := Dx.map LinkDefX.erase

/-- A `LinkDefX` entry is backed by a real recorded `DefOk` from some checked article. -/
def LinkDefXOk (g : Store) : LinkDefX → Prop
  | .cdef _ rhs =>
    tmImage g rhs ∧ forgetAll (eraseTm rhs) = eraseTm rhs ∧ CdefE (eraseTm rhs)
  | .tdef _ _ _ vs pred =>
    tmImage g pred ∧ forgetAll (eraseTm pred) = eraseTm pred ∧ TdefE (eraseTm pred) vs

-- Collect every `XFDef` (including nested `wdefs`) from all transferred exports.
mutual
def flatXFDef : XFDef → List XFDef
  | d@(.cdef _ _ _) => [d]
  | d@(.tdef _ _ _ _ _ wdefs _) => d :: flatXFDefs wdefs

def flatXFDefs : List XFDef → List XFDef
  | [] => []
  | d :: ds => flatXFDef d ++ flatXFDefs ds
end

mutual
theorem flatXFDef_ok {s g : Store} : (d : XFDef) → XFDefOk s g d →
    ∀ d', d' ∈ flatXFDef d → XFDefOk s g d'
  | .cdef _ _ _, hd, d', hm => by
    simp only [flatXFDef, List.mem_singleton] at hm; subst hm; exact hd
  | .tdef _ _ _ _ _ wdefs _, hd, d', hm => by
    simp only [flatXFDef, List.mem_cons] at hm
    rcases hm with rfl | hm
    · exact hd
    · simp only [XFDefOk] at hd
      obtain ⟨_, _, _, _, _, _, _, _, _, hwd⟩ := hd
      exact flatXFDefs_ok wdefs hwd d' hm

theorem flatXFDefs_ok {s g : Store} : (ws : List XFDef) → (∀ w, w ∈ ws → XFDefOk s g w) →
    ∀ y, y ∈ flatXFDefs ws → XFDefOk s g y
  | [], _, _, h => by cases h
  | w :: ws, hw, y, hy => by
    simp only [flatXFDefs, List.mem_append] at hy
    rcases hy with hy | hy
    · exact flatXFDef_ok w (hw w List.mem_cons_self) y hy
    · exact flatXFDefs_ok ws (fun z hz => hw z (List.mem_cons_of_mem _ hz)) y hy
end

def allXFDefs (ls : List (List XFThm)) : List XFDef :=
  ls.flatMap fun l => l.flatMap fun y => flatXFDefs y.defs

theorem allXFDefs_ok {g : Store} {ls : List (List XFThm)}
    (hok : ∀ l, l ∈ ls → ∃ s, StoreOk s ∧ ∀ x, x ∈ l → XFThmOk s g x) :
    ∀ d, d ∈ allXFDefs ls → ∃ s, StoreOk s ∧ XFDefOk s g d := by
  intro d hd
  simp only [allXFDefs, List.mem_flatMap] at hd
  obtain ⟨l, hl, y, hy, hfd⟩ := hd
  obtain ⟨s, hs, hyl⟩ := hok l hl
  exact ⟨s, hs, flatXFDefs_ok y.defs (hyl y hy).2.2.2.2.2.2.2 d hfd⟩

/-! ## Computable DAG well-formedness (`dagWFG`) -/

def tyNoOpB (bad : HashSet OTName) : HolType → Bool
  | .mk _ (.var _) => true
  | .mk _ (.op n _ args) => !(bad.contains n) && tyListNoOpB bad args
where
  tyListNoOpB (bad : HashSet OTName) : List HolType → Bool
    | [] => true
    | t :: ts => tyNoOpB bad t && tyListNoOpB bad ts

mutual
theorem tyNoOpB_sound {bad : HashSet OTName} {P : OTName → Prop}
    (hb : ∀ n, P n → bad.contains n = true) :
    (t : HolType) → tyNoOpB bad t = true → TyNoOp P (eraseTy t)
  | .mk _ (.var _), _ => trivial
  | .mk _ (.op n _ args), h => by
    simp only [tyNoOpB, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact ⟨fun hp => (by rw [hb n hp] at h; cases h.1), tyListNoOpB_sound hb args h.2⟩

theorem tyListNoOpB_sound {bad : HashSet OTName} {P : OTName → Prop}
    (hb : ∀ n, P n → bad.contains n = true) :
    (ts : List HolType) → tyNoOpB.tyListNoOpB bad ts = true → TyNoOpList P (eraseTyList ts)
  | [], _ => trivial
  | t :: ts, h => by
    simp only [tyNoOpB.tyListNoOpB, Bool.and_eq_true] at h
    exact ⟨tyNoOpB_sound hb t h.1, tyListNoOpB_sound hb ts h.2⟩
end

def tmNoOpB (bad : HashSet OTName) (t : Term) : Bool :=
  leafAllB (fun _ _ ty => tyNoOpB bad ty) (fun _ ty => tyNoOpB bad ty) (tyNoOpB bad) t

theorem tmNoOpB_sound {bad : HashSet OTName} {P : OTName → Prop}
    (hb : ∀ n, P n → bad.contains n = true) : (t : Term) → tmNoOpB bad t = true →
    TmNoOp P (eraseTm t)
  | .mk _ (.const _ _ ty), h => tyNoOpB_sound hb ty h
  | .mk _ (.fvar _ ty), h => tyNoOpB_sound hb ty h
  | .mk _ (.bvar _ _), _ => trivial
  | .mk _ (.app f a _), h => by
    simp only [tmNoOpB, leafAllB, Bool.and_eq_true] at h
    exact ⟨tmNoOpB_sound hb f h.1, tmNoOpB_sound hb a h.2⟩
  | .mk _ (.abs b x _), h => by
    simp only [tmNoOpB, leafAllB, Bool.and_eq_true] at h
    exact ⟨tyNoOpB_sound hb b h.1, tmNoOpB_sound hb x h.2⟩

def tmNoConstB (bad : HashSet OTName) (t : Term) : Bool :=
  leafAllB (fun n _ _ => !(bad.contains n)) (fun _ _ => true) (fun _ => true) t

theorem tmNoConstB_sound {bad : HashSet OTName} {P : OTName → Prop}
    (hb : ∀ n, P n → bad.contains n = true) : (t : Term) → tmNoConstB bad t = true →
    TmNoConst P (eraseTm t)
  | .mk _ (.const n _ _), h => by
    simp only [tmNoConstB, leafAllB, Bool.not_eq_true'] at h
    exact fun hp => by rw [hb n hp] at h; cases h
  | .mk _ (.fvar _ _), _ => trivial
  | .mk _ (.bvar _ _), _ => trivial
  | .mk _ (.app f a _), h => by
    simp only [tmNoConstB, leafAllB, Bool.and_eq_true] at h
    exact ⟨tmNoConstB_sound hb f h.1, tmNoConstB_sound hb a h.2⟩
  | .mk _ (.abs _ x _), h => by
    simp only [tmNoConstB, leafAllB, Bool.and_eq_true] at h
    exact ⟨trivial, tmNoConstB_sound hb x h.2⟩

/-- Computable `InstSigTm (sigOf (eLD rest)) (eraseTm t)` using `tyMatchE` (or `tyMatchG` on
erased types). Since `t` and every entry of `rest` live in the forgotten store `g`, `tyMatchE`
against `sigMap` runs on small type signatures (typically < 10 nodes) with memoization by `t.id`. -/
def sigMapOf : List LinkDefX → HashMap OTName HolType
  | [] => {}
  | .cdef c rhs :: rest => (sigMapOf rest).insert c (eraseTy rhs.typeOf)
  | .tdef tn a r vs pred :: rest =>
    let rTy := firstArg (eraseTm pred).typeOf
    let tTy := HolType.mk 0 (.op tn .undef (tvars vs))
    ((sigMapOf rest).insert r (arrowAt 0 tTy rTy)).insert a (arrowAt 0 rTy tTy)

theorem sigMapOf_get (D : List LinkDefX) (n : OTName) :
    (match (sigMapOf D).get? n with | some pat => some pat | none => primPat n) =
      sigOf (eLD D) n := by
  induction D with
  | nil => simp [sigMapOf, eLD, sigOf]
  | cons d rest ih =>
    cases d with
    | cdef c rhs =>
      simp only [sigMapOf, eLD, List.map_cons, LinkDefX.erase, sigOf]
      rw [HashMap.get?_insert]
      by_cases hnc : n = c
      · subst hnc; simp [typeOf_erase]
      · have hbc : (c == n) = false := by simpa [beq_iff_eq] using Ne.symm hnc
        rw [hbc, ite_eq_right hnc]; exact ih
    | tdef tn a r vs pred =>
      simp only [sigMapOf, eLD, List.map_cons, LinkDefX.erase, sigOf]
      rw [HashMap.get?_insert]
      by_cases hna : n = a
      · subst hna; simp
      · have hba : (a == n) = false := by simpa [beq_iff_eq] using Ne.symm hna
        rw [hba, ite_eq_right hna, HashMap.get?_insert]
        by_cases hnr : n = r
        · subst hnr; simp
        · have hbr : (r == n) = false := by simpa [beq_iff_eq] using Ne.symm hnr
          rw [hbr, ite_eq_right hnr]; exact ih

/-- Check `InstSig (sigOf (eLD D)) n (eraseTy ty)` on a forgotten type `ty` (in `g`, so
`forgetTy (eraseTy ty) = eraseTy ty`). -/
def instSigTyB (sm : HashMap OTName HolType) (n : OTName) (ty : HolType) : Bool :=
  match sm.get? n with
  | some pat => (tyMatchE pat (eraseTy ty) []).isSome
  | none =>
    match primPat n with
    | some pat => (tyMatchE pat (eraseTy ty) []).isSome
    | none => true

def instSigTmB (sm : HashMap OTName HolType) (t : Term) : Bool :=
  leafAllB (fun n _ ty => instSigTyB sm n ty) (fun _ _ => true) (fun _ => true) t

theorem instSigTmB_sound (D : List LinkDefX) : (t : Term) → forgetAll (eraseTm t) = eraseTm t →
    instSigTmB (sigMapOf D) t = true → InstSigTm (sigOf (eLD D)) (eraseTm t)
  | .mk _ (.const n _ ty), hft, h => by
    have hfty : forgetTy (eraseTy ty) = eraseTy ty := by
      have := congrArg Term.typeOf hft
      simpa [eraseTm, eraseTKind, forgetAll, Term.typeOf] using this
    simp only [instSigTmB, leafAllB, instSigTyB] at h
    simp only [eraseTm, eraseTKind, InstSigTm, leafAll, InstSig, hfty, ← sigMapOf_get D n]
    cases hm : (sigMapOf D).get? n with
    | some pat =>
      simp only [hm] at h
      obtain ⟨σ, hσ⟩ := Option.isSome_iff_exists.mp h
      exact tyMatchE_inst hσ
    | none =>
      simp only [hm] at h
      cases hp : primPat n with
      | none => trivial
      | some pat =>
        simp only [hp] at h
        obtain ⟨σ, hσ⟩ := Option.isSome_iff_exists.mp h
        exact tyMatchE_inst hσ
  | .mk _ (.fvar _ _), _, _ => trivial
  | .mk _ (.bvar _ _), _, _ => trivial
  | .mk _ (.app f a _), hft, h => by
    simp only [instSigTmB, leafAllB, Bool.and_eq_true] at h
    simp only [eraseTm, eraseTKind, forgetAll, Term.mk.injEq, TKind.app.injEq] at hft
    exact ⟨instSigTmB_sound D f hft.2.1 h.1, instSigTmB_sound D a hft.2.2.1 h.2⟩
  | .mk _ (.abs _ x _), hft, h => by
    simp only [instSigTmB, leafAllB, Bool.and_eq_true] at h
    simp only [eraseTm, eraseTKind, forgetAll, Term.mk.injEq, TKind.abs.injEq] at hft
    exact ⟨trivial, instSigTmB_sound D x hft.2.2.1 h.2⟩

/-- Check `LinkDAGWF` on a latest-first list `Dx` in linear time (building `sigMapOf` bottom-up
via recursion so each entry checks its RHS/predicate against the suffix `rest`!). -/
def dagWFG (laterC laterT : HashSet OTName) : List LinkDefX → Option (HashMap OTName HolType)
  | [] => some {}
  | .cdef c rhs :: rest =>
    if laterC.contains c || c == eqName then none
    else
      let laterC' := laterC.insert c
      if !tmNoConstB laterC' rhs || !tmNoOpB laterT rhs || !tyNoOpB laterT rhs.typeOf then none
      else
        match dagWFG laterC' laterT rest with
        | none => none
        | some sm =>
          if instSigTmB sm rhs then some (sm.insert c (eraseTy rhs.typeOf)) else none
  | .tdef tn a r vs pred :: rest =>
    if laterT.contains tn || tn == boolName || tn == arrowName ||
       laterC.contains a || laterC.contains r || a == r ||
       a == eqName || r == eqName then none
    else
      let laterC' := (laterC.insert a).insert r
      let laterT' := laterT.insert tn
      if !tmNoConstB laterC' pred || !tmNoOpB laterT' pred ||
         !tyNoOpB laterT' (firstArg pred.typeOf) then none
      else
        match dagWFG laterC' laterT' rest with
        | none => none
        | some sm =>
          if instSigTmB sm pred then
            let rTy := firstArg (eraseTm pred).typeOf
            let tTy := HolType.mk 0 (.op tn .undef (tvars vs))
            some ((sm.insert r (arrowAt 0 tTy rTy)).insert a (arrowAt 0 rTy tTy))
          else none

theorem dagWFG_sound {g : Store} :
    (Dx : List LinkDefX) → (∀ d, d ∈ Dx → LinkDefXOk g d) →
    ∀ {laterC laterT : HashSet OTName} {lC lT : List OTName} {sm : HashMap OTName HolType},
    (∀ n, n ∈ lC → laterC.contains n = true) →
    (∀ n, n ∈ lT → laterT.contains n = true) →
    dagWFG laterC laterT Dx = some sm →
    LinkDAGWF lC lT (eLD Dx) ∧ sm = sigMapOf Dx
  | [], _, _, _, _, _, _, _, _, h => by
    simp only [dagWFG, Option.some.injEq] at h; subst h
    exact ⟨trivial, rfl⟩
  | .cdef c rhs :: rest, hDx, laterC, laterT, lC, lT, sm, hC, hT, h => by
    have hd := hDx _ List.mem_cons_self
    simp only [dagWFG] at h
    split at h; · cases h
    rename_i hbad
    split at h; · cases h
    rename_i hno
    cases hrec : dagWFG (laterC.insert c) laterT rest with
    | none => simp only [hrec] at h; cases h
    | some sm' =>
      simp only [hrec] at h
      split at h
      · rename_i hinst
        cases h
        have hC' : ∀ n, n ∈ c :: lC → (laterC.insert c).contains n = true := fun n hn => by
          rw [HashSet.contains_insert]
          rcases List.mem_cons.mp hn with rfl | hn
          · simp
          · simp [hC n hn]
        obtain ⟨hrest, rfl⟩ := dagWFG_sound rest (fun d hd' => hDx d (List.mem_cons_of_mem _ hd'))
          hC' hT hrec
        simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hbad
        simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hno
        refine ⟨⟨fun hm => hbad.1 (hC c hm), hbad.2, hd.2.1, hd.2.2, ?_, ?_, ?_, ?_, hrest⟩, rfl⟩
        · exact tmNoConstB_sound (fun n hn => by
            rcases hn with rfl | hn
            · exact hC' n List.mem_cons_self
            · exact hC' n (List.mem_cons_of_mem _ hn)) rhs hno.1.1
        · exact tmNoOpB_sound hT rhs hno.1.2
        · rw [typeOf_erase]; exact tyNoOpB_sound hT rhs.typeOf hno.2
        · exact instSigTmB_sound rest rhs hd.2.1 hinst
      · cases h
  | .tdef tn a r vs pred :: rest, hDx, laterC, laterT, lC, lT, sm, hC, hT, h => by
    have hd := hDx _ List.mem_cons_self
    simp only [dagWFG] at h
    split at h; · cases h
    rename_i hbad
    split at h; · cases h
    rename_i hno
    cases hrec : dagWFG ((laterC.insert a).insert r) (laterT.insert tn) rest with
    | none => simp only [hrec] at h; cases h
    | some sm' =>
      simp only [hrec] at h
      split at h
      · rename_i hinst
        cases h
        have hC' : ∀ n, n ∈ a :: r :: lC → ((laterC.insert a).insert r).contains n = true := fun n hn => by
          rw [HashSet.contains_insert, HashSet.contains_insert]
          rcases List.mem_cons.mp hn with rfl | hn
          · simp
          · rcases List.mem_cons.mp hn with rfl | hn
            · simp
            · simp [hC n hn]
        have hT' : ∀ n, n ∈ tn :: lT → (laterT.insert tn).contains n = true := fun n hn => by
          rw [HashSet.contains_insert]
          rcases List.mem_cons.mp hn with rfl | hn
          · simp
          · simp [hT n hn]
        obtain ⟨hrest, rfl⟩ := dagWFG_sound rest (fun d hd' => hDx d (List.mem_cons_of_mem _ hd'))
          hC' hT' hrec
        simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hbad
        simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hno
        refine ⟨⟨fun hm => hbad.1.1.1.1.1.1.1 (hT tn hm), hbad.1.1.1.1.1.1.2,
          hbad.1.1.1.1.1.2, fun hm => hbad.1.1.1.1.2 (hC a hm),
          fun hm => hbad.1.1.1.2 (hC r hm), hbad.1.1.2,
          hbad.1.2, hbad.2,
          hd.2.1, hd.2.2, ?_, ?_, ?_, ?_, hrest⟩, rfl⟩
        · exact tmNoConstB_sound (fun n hn => by
            rcases hn with rfl | rfl | hn
            · exact hC' n List.mem_cons_self
            · exact hC' n (List.mem_cons_of_mem _ List.mem_cons_self)
            · exact hC' n (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hn))) pred hno.1.1
        · exact tmNoOpB_sound (fun n hn => by
            rcases hn with rfl | hn
            · exact hT' n List.mem_cons_self
            · exact hT' n (List.mem_cons_of_mem _ hn)) pred hno.1.2
        · rw [typeOf_erase, firstArg_erase]
          exact tyNoOpB_sound (fun n hn => by
            rcases hn with rfl | hn
            · exact hT' n List.mem_cons_self
            · exact hT' n (List.mem_cons_of_mem _ hn)) (firstArg pred.typeOf) hno.2
        · exact instSigTmB_sound rest pred hd.2.1 hinst
      · cases h

/-! ## Checking definitions, type-instance matching, and axiom resolution -/

/-- Check that `XFDef` (and recursively all `wdefs`) matches an entry of `Dx`, indexed by
fast hash maps `cMap : OTName → Term` and `tMap : OTName → (OTName × OTName × List String × Term)`. -/
structure DagMaps where
  cMap : HashMap OTName Term
  tMap : HashMap OTName (OTName × OTName × List String × Term)

def dagMapsOf : List LinkDefX → DagMaps
  | [] => ⟨{}, {}⟩
  | .cdef n rhs :: rest =>
    let m := dagMapsOf rest
    { m with cMap := m.cMap.insert n rhs }
  | .tdef tn a r vs pred :: rest =>
    let m := dagMapsOf rest
    { m with tMap := m.tMap.insert tn (a, r, vs, pred) }

theorem dagMapsOf_cdef_mem : (Dx : List LinkDefX) → ∀ {n : OTName} {rhs : Term},
    (dagMapsOf Dx).cMap.get? n = some rhs → LinkDefX.cdef n rhs ∈ Dx
  | [], _, _, h => by simp [dagMapsOf] at h
  | .cdef c r :: rest, n, rhs, h => by
    simp only [dagMapsOf] at h
    rw [HashMap.get?_insert] at h
    split at h
    · rename_i he; cases h; rw [← eq_of_beq he]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (dagMapsOf_cdef_mem rest h)
  | .tdef _ _ _ _ _ :: rest, n, rhs, h =>
    List.mem_cons_of_mem _ (dagMapsOf_cdef_mem rest h)

theorem dagMapsOf_tdef_mem : (Dx : List LinkDefX) →
    ∀ {tn a r : OTName} {vs : List String} {pred : Term},
    (dagMapsOf Dx).tMap.get? tn = some (a, r, vs, pred) → LinkDefX.tdef tn a r vs pred ∈ Dx
  | [], _, _, _, _, _, h => by simp [dagMapsOf] at h
  | .cdef _ _ :: rest, tn, a, r, vs, pred, h =>
    List.mem_cons_of_mem _ (dagMapsOf_tdef_mem rest h)
  | .tdef tn' a' r' vs' pred' :: rest, tn, a, r, vs, pred, h => by
    simp only [dagMapsOf] at h
    rw [HashMap.get?_insert] at h
    split at h
    · rename_i he; cases h; rw [← eq_of_beq he]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (dagMapsOf_tdef_mem rest h)

mutual
def defInDagF (dm : DagMaps) : XFDef → Bool
  | .cdef n rhs _ =>
    match dm.cMap.get? n with
    | some R => R.id == rhs.id
    | none => false
  | .tdef tn a r vs pred wdefs _ =>
    match dm.tMap.get? tn with
    | some (a', r', vs', P) =>
      a == a' && r == r' && vs == vs' && P.id == pred.id && defsInDagF dm wdefs
    | none => false

def defsInDagF (dm : DagMaps) : List XFDef → Bool
  | [] => true
  | d :: ds => defInDagF dm d && defsInDagF dm ds
end

mutual
theorem defInDagF_sound {s g : Store} (hg : StoreOk g) {Dx : List LinkDefX}
    (hDx : ∀ d, d ∈ Dx → LinkDefXOk g d) :
    (x : XFDef) → XFDefOk s g x → defInDagF (dagMapsOf Dx) x = true →
    DefInDAG (eLD Dx) x.orig
  | .cdef n rhs orig, hx, h => by
    simp only [XFDefOk] at hx
    obtain ⟨origRhs, rfl, _, hri, hre⟩ := hx
    simp only [defInDagF] at h
    cases hm : (dagMapsOf Dx).cMap.get? n with
    | none => simp only [hm] at h; cases h
    | some R =>
      simp only [hm, beq_iff_eq] at h
      have hmem := dagMapsOf_cdef_mem Dx hm
      have hRi := (hDx _ hmem).1
      have heq := (id_eq_iff hg hRi hri).mp h
      simp only [XFDef.orig, DefInDAG]
      rw [← hre, ← heq]
      exact List.mem_map_of_mem (f := LinkDefX.erase) hmem
  | .tdef tn a r vs pred wdefs orig, hx, h => by
    simp only [XFDefOk] at hx
    obtain ⟨origPred, wit, waxs, origWdefs, rfl, _, hpi, hpe, hwm, hwd⟩ := hx
    simp only [defInDagF] at h
    cases hm : (dagMapsOf Dx).tMap.get? tn with
    | none => simp only [hm] at h; cases h
    | some entry =>
      obtain ⟨a', r', vs', P⟩ := entry
      simp only [hm, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hpid⟩, hwok⟩ := h
      have hmem := dagMapsOf_tdef_mem Dx hm
      have hPi := (hDx _ hmem).1
      have heq := (id_eq_iff hg hPi hpi).mp hpid
      simp only [XFDef.orig, DefInDAG]
      refine ⟨?_, ?_⟩
      · rw [← hpe, ← heq]
        exact List.mem_map_of_mem (f := LinkDefX.erase) hmem
      · intro d' hd'
        rw [← hwm] at hd'
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hd'
        exact defsInDagF_sound hg hDx wdefs hwd hwok y hy

theorem defsInDagF_sound {s g : Store} (hg : StoreOk g) {Dx : List LinkDefX}
    (hDx : ∀ d, d ∈ Dx → LinkDefXOk g d) :
    (xs : List XFDef) → (∀ x, x ∈ xs → XFDefOk s g x) → defsInDagF (dagMapsOf Dx) xs = true →
    ∀ x, x ∈ xs → DefInDAG (eLD Dx) x.orig
  | [], _, _, _, hm => absurd hm List.not_mem_nil
  | x :: xs, hxs, h, y, hy => by
    simp only [defsInDagF, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hy with hxy | hy
    · rw [hxy]; exact defInDagF_sound hg hDx x (hxs x List.mem_cons_self) h.1
    · exact defsInDagF_sound hg hDx xs (fun z hz => hxs z (List.mem_cons_of_mem _ hz)) h.2 y hy
end

/-- Match a forgotten pattern term against a forgotten target term in `g` by finding a type
substitution `σ` such that `tmTySubst σ (eraseTm pat) = eraseTm tgt`. -/
def tmTyMatchG : Term → Term → List (String × HolType) → Option (List (String × HolType))
  | .mk _ (.const n _ pty), .mk _ (.const n' _ tty), acc =>
    if n == n' then tyMatchG pty tty acc else none
  | .mk _ (.fvar n pty), .mk _ (.fvar n' tty), acc =>
    if n == n' then tyMatchG pty tty acc else none
  | .mk _ (.bvar i pty), .mk _ (.bvar i' tty), acc =>
    if i == i' then tyMatchG pty tty acc else none
  | .mk _ (.app pf pa pty), .mk _ (.app tf ta tty), acc =>
    match tyMatchG pty tty acc with
    | some acc1 =>
      match tmTyMatchG pf tf acc1 with
      | some acc2 => tmTyMatchG pa ta acc2
      | none => none
    | none => none
  | .mk _ (.abs pb px pty), .mk _ (.abs tb tx tty), acc =>
    match tyMatchG pb tb acc with
    | some acc1 =>
      match tyMatchG pty tty acc1 with
      | some acc2 => tmTyMatchG px tx acc2
      | none => none
    | none => none
  | _, _, _ => none

theorem tmTyMatchG_sound {g : Store} (hg : StoreOk g) :
    (P T : Term) → tmImage g P → tmImage g T →
    eraseTm P = forgetAll P → eraseTm T = forgetAll T →
    ∀ (acc σ : List (String × HolType)), AccOk g acc →
    tmTyMatchG P T acc = some σ →
    Extends (eraseAcc acc) (eraseAcc σ) ∧ AccOk g σ ∧
      ∀ σ', Extends (eraseAcc σ) σ' → tmTySubst (substOf σ') (eraseTm P) = eraseTm T
  | .mk _ (.const n p pty), .mk _ (.const n' p' tty), hP, hT, hfP, hfT, acc, σ, hacc, h => by
    have hPk := hg.tmOk _ hP
    have hTk := hg.tmOk _ hT
    simp only [tmTyMatchG] at h
    split at h
    · rename_i hn
      have hn' := eq_of_beq hn; subst hn'
      obtain ⟨hEq, hAcc⟩ := tyMatchG_eq hg pty tty acc hPk.2.1 hTk.2.1 hacc
      have hmE : tyMatchE (eraseTy pty) (eraseTy tty) (eraseAcc acc) = some (eraseAcc σ) := by
        rw [← hEq, h]; rfl
      obtain ⟨hExt, hSub⟩ := tyMatchE_sound (eraseTy pty) (eraseTy tty) (eraseAcc acc) (eraseAcc σ) hmE
      have hpU : eraseCProv p = .undef := by
        simp only [eraseTm, eraseTKind, forgetAll, Term.mk.injEq, TKind.const.injEq] at hfP
        exact hfP.2.2.1
      have hpU' : eraseCProv p' = .undef := by
        simp only [eraseTm, eraseTKind, forgetAll, Term.mk.injEq, TKind.const.injEq] at hfT
        exact hfT.2.2.1
      refine ⟨hExt, hAcc σ h, fun σ' h' => ?_⟩
      simp only [eraseTm, eraseTKind, tmTySubst, hpU, hpU', hSub σ' h']
    · cases h
  | .mk _ (.fvar n pty), .mk _ (.fvar n' tty), hP, hT, _, _, acc, σ, hacc, h => by
    have hPk := hg.tmOk _ hP
    have hTk := hg.tmOk _ hT
    simp only [tmTyMatchG] at h
    split at h
    · rename_i hn
      have hn' := eq_of_beq hn; subst hn'
      obtain ⟨hEq, hAcc⟩ := tyMatchG_eq hg pty tty acc hPk hTk hacc
      have hmE : tyMatchE (eraseTy pty) (eraseTy tty) (eraseAcc acc) = some (eraseAcc σ) := by
        rw [← hEq, h]; rfl
      obtain ⟨hExt, hSub⟩ := tyMatchE_sound (eraseTy pty) (eraseTy tty) (eraseAcc acc) (eraseAcc σ) hmE
      refine ⟨hExt, hAcc σ h, fun σ' h' => ?_⟩
      simp only [eraseTm, eraseTKind, tmTySubst, hSub σ' h']
    · cases h
  | .mk _ (.bvar i pty), .mk _ (.bvar i' tty), hP, hT, _, _, acc, σ, hacc, h => by
    have hPk := hg.tmOk _ hP
    have hTk := hg.tmOk _ hT
    simp only [tmTyMatchG] at h
    split at h
    · rename_i hi
      have hi' := eq_of_beq hi; subst hi'
      obtain ⟨hEq, hAcc⟩ := tyMatchG_eq hg pty tty acc hPk hTk hacc
      have hmE : tyMatchE (eraseTy pty) (eraseTy tty) (eraseAcc acc) = some (eraseAcc σ) := by
        rw [← hEq, h]; rfl
      obtain ⟨hExt, hSub⟩ := tyMatchE_sound (eraseTy pty) (eraseTy tty) (eraseAcc acc) (eraseAcc σ) hmE
      refine ⟨hExt, hAcc σ h, fun σ' h' => ?_⟩
      simp only [eraseTm, eraseTKind, tmTySubst, hSub σ' h']
    · cases h
  | .mk _ (.app pf pa pty), .mk _ (.app tf ta tty), hP, hT, hfP, hfT, acc, σ, hacc, h => by
    have hPk := hg.tmOk _ hP
    have hTk := hg.tmOk _ hT
    simp only [eraseTm, eraseTKind, forgetAll, Term.mk.injEq, TKind.app.injEq] at hfP hfT
    simp only [tmTyMatchG] at h
    cases h1 : tyMatchG pty tty acc with
    | none => simp only [h1] at h; cases h
    | some acc1 =>
      simp only [h1] at h
      obtain ⟨hEq1, hAcc1⟩ := tyMatchG_eq hg pty tty acc hPk.2.2 hTk.2.2 hacc
      have hmE1 : tyMatchE (eraseTy pty) (eraseTy tty) (eraseAcc acc) = some (eraseAcc acc1) := by
        rw [← hEq1, h1]; rfl
      obtain ⟨hExt1, hSub1⟩ := tyMatchE_sound (eraseTy pty) (eraseTy tty) (eraseAcc acc) (eraseAcc acc1) hmE1
      cases h2 : tmTyMatchG pf tf acc1 with
      | none => simp only [h2] at h; cases h
      | some acc2 =>
        simp only [h2] at h
        obtain ⟨hExt2, hAcc2, hSub2⟩ :=
          tmTyMatchG_sound hg pf tf hPk.1 hTk.1 hfP.2.1 hfT.2.1 acc1 acc2 (hAcc1 acc1 h1) h2
        obtain ⟨hExt3, hAcc3, hSub3⟩ :=
          tmTyMatchG_sound hg pa ta hPk.2.1 hTk.2.1 hfP.2.2.1 hfT.2.2.1 acc2 σ hAcc2 h
        refine ⟨hExt1.trans (hExt2.trans hExt3), hAcc3, fun σ' h' => ?_⟩
        simp only [eraseTm, eraseTKind, tmTySubst,
          hSub1 σ' (hExt2.trans (hExt3.trans h')), hSub2 σ' (hExt3.trans h'), hSub3 σ' h']
  | .mk _ (.abs pb px pty), .mk _ (.abs tb tx tty), hP, hT, hfP, hfT, acc, σ, hacc, h => by
    have hPk := hg.tmOk _ hP
    have hTk := hg.tmOk _ hT
    simp only [eraseTm, eraseTKind, forgetAll, Term.mk.injEq, TKind.abs.injEq] at hfP hfT
    simp only [tmTyMatchG] at h
    cases h1 : tyMatchG pb tb acc with
    | none => simp only [h1] at h; cases h
    | some acc1 =>
      simp only [h1] at h
      obtain ⟨hEq1, hAcc1⟩ := tyMatchG_eq hg pb tb acc hPk.1 hTk.1 hacc
      have hmE1 : tyMatchE (eraseTy pb) (eraseTy tb) (eraseAcc acc) = some (eraseAcc acc1) := by
        rw [← hEq1, h1]; rfl
      obtain ⟨hExt1, hSub1⟩ := tyMatchE_sound (eraseTy pb) (eraseTy tb) (eraseAcc acc) (eraseAcc acc1) hmE1
      cases h2 : tyMatchG pty tty acc1 with
      | none => simp only [h2] at h; cases h
      | some acc2 =>
        simp only [h2] at h
        obtain ⟨hEq2, hAcc2⟩ := tyMatchG_eq hg pty tty acc1 hPk.2.2 hTk.2.2 (hAcc1 acc1 h1)
        have hmE2 : tyMatchE (eraseTy pty) (eraseTy tty) (eraseAcc acc1) = some (eraseAcc acc2) := by
          rw [← hEq2, h2]; rfl
        obtain ⟨hExt2, hSub2⟩ := tyMatchE_sound (eraseTy pty) (eraseTy tty) (eraseAcc acc1) (eraseAcc acc2) hmE2
        obtain ⟨hExt3, hAcc3, hSub3⟩ :=
          tmTyMatchG_sound hg px tx hPk.2.1 hTk.2.1 hfP.2.2.1 hfT.2.2.1 acc2 σ (hAcc2 acc2 h2) h
        refine ⟨hExt1.trans (hExt2.trans hExt3), hAcc3, fun σ' h' => ?_⟩
        simp only [eraseTm, eraseTKind, tmTySubst,
          hSub1 σ' (hExt2.trans (hExt3.trans h')), hSub2 σ' (hExt3.trans h'), hSub3 σ' h']
  | .mk _ (.const ..), .mk _ (.fvar ..), _, _, _, _, _, _, _, h
  | .mk _ (.const ..), .mk _ (.bvar ..), _, _, _, _, _, _, _, h
  | .mk _ (.const ..), .mk _ (.app ..), _, _, _, _, _, _, _, h
  | .mk _ (.const ..), .mk _ (.abs ..), _, _, _, _, _, _, _, h
  | .mk _ (.fvar ..), .mk _ (.const ..), _, _, _, _, _, _, _, h
  | .mk _ (.fvar ..), .mk _ (.bvar ..), _, _, _, _, _, _, _, h
  | .mk _ (.fvar ..), .mk _ (.app ..), _, _, _, _, _, _, _, h
  | .mk _ (.fvar ..), .mk _ (.abs ..), _, _, _, _, _, _, _, h
  | .mk _ (.bvar ..), .mk _ (.const ..), _, _, _, _, _, _, _, h
  | .mk _ (.bvar ..), .mk _ (.fvar ..), _, _, _, _, _, _, _, h
  | .mk _ (.bvar ..), .mk _ (.app ..), _, _, _, _, _, _, _, h
  | .mk _ (.bvar ..), .mk _ (.abs ..), _, _, _, _, _, _, _, h
  | .mk _ (.app ..), .mk _ (.const ..), _, _, _, _, _, _, _, h
  | .mk _ (.app ..), .mk _ (.fvar ..), _, _, _, _, _, _, _, h
  | .mk _ (.app ..), .mk _ (.bvar ..), _, _, _, _, _, _, _, h
  | .mk _ (.app ..), .mk _ (.abs ..), _, _, _, _, _, _, _, h
  | .mk _ (.abs ..), .mk _ (.const ..), _, _, _, _, _, _, _, h
  | .mk _ (.abs ..), .mk _ (.fvar ..), _, _, _, _, _, _, _, h
  | .mk _ (.abs ..), .mk _ (.bvar ..), _, _, _, _, _, _, _, h
  | .mk _ (.abs ..), .mk _ (.app ..), _, _, _, _, _, _, _, h => by simp [tmTyMatchG] at h

/-- Skeleton hash key of a term ignoring all type annotations (used only as an untrusted index
to find candidate earlier exports for type-variable instantiation matching; `tmTyMatchG`
verifies every match!). -/
def skelKey : Term → UInt64
  | .mk _ (.const n _ _) => mixHash 1 (hash n)
  | .mk _ (.fvar n _) => mixHash 2 (hash n)
  | .mk _ (.bvar i _) => mixHash 3 (hash i)
  | .mk _ (.app f a _) => mixHash 4 (mixHash (skelKey f) (skelKey a))
  | .mk _ (.abs _ x _) => mixHash 5 (skelKey x)

/-- Match one hypothesis pattern `h'` against the first matching hypothesis in `ahs`, extending `acc`. -/
def matchHypAnyG (h' : Term) : List Term → List (String × HolType) → Option (List (String × HolType))
  | [], _ => none
  | h :: hs, acc =>
    match tmTyMatchG h' h acc with
    | some acc' => some acc'
    | none => matchHypAnyG h' hs acc

/-- Match every hypothesis pattern in `yhs` against hypotheses in `ahs`, threading one consistent
type substitution `acc`. -/
def matchHypsG : List Term → List Term → List (String × HolType) → Option (List (String × HolType))
  | [], _, acc => some acc
  | h' :: rest, ahs, acc =>
    match matchHypAnyG h' ahs acc with
    | some acc1 => matchHypsG rest ahs acc1
    | none => none

theorem matchHypAnyG_sound {g : Store} (hg : StoreOk g) (h' : Term) (hh'i : tmImage g h')
    (hh'f : eraseTm h' = forgetAll h') :
    (ahs : List Term) → (∀ h, h ∈ ahs → tmImage g h ∧ eraseTm h = forgetAll h) →
    ∀ {acc σ : List (String × HolType)}, AccOk g acc → matchHypAnyG h' ahs acc = some σ →
    Extends (eraseAcc acc) (eraseAcc σ) ∧ AccOk g σ ∧
      ∃ h, h ∈ ahs ∧ ∀ σ', Extends (eraseAcc σ) σ' → tmTySubst (substOf σ') (eraseTm h') = eraseTm h
  | [], _, _, _, _, hm => by simp [matchHypAnyG] at hm
  | h :: hs, hahs, acc, σ, hacc, hm => by
    simp only [matchHypAnyG] at hm
    cases h1 : tmTyMatchG h' h acc with
    | some acc' =>
      simp only [h1, Option.some.injEq] at hm; subst hm
      have hh := hahs h List.mem_cons_self
      obtain ⟨hExt, hAcc, hSub⟩ := tmTyMatchG_sound hg h' h hh'i hh.1 hh'f hh.2 acc acc' hacc h1
      exact ⟨hExt, hAcc, h, List.mem_cons_self, hSub⟩
    | none =>
      simp only [h1] at hm
      obtain ⟨hExt, hAcc, h0, hh0, hSub⟩ :=
        matchHypAnyG_sound hg h' hh'i hh'f hs (fun x hx => hahs x (List.mem_cons_of_mem _ hx)) hacc hm
      exact ⟨hExt, hAcc, h0, List.mem_cons_of_mem _ hh0, hSub⟩

theorem matchHypsG_sound {g : Store} (hg : StoreOk g) :
    (yhs ahs : List Term) →
    (∀ h', h' ∈ yhs → tmImage g h' ∧ eraseTm h' = forgetAll h') →
    (∀ h, h ∈ ahs → tmImage g h ∧ eraseTm h = forgetAll h) →
    ∀ {acc σ : List (String × HolType)}, AccOk g acc → matchHypsG yhs ahs acc = some σ →
    Extends (eraseAcc acc) (eraseAcc σ) ∧ AccOk g σ ∧
      ∀ h', h' ∈ yhs → ∃ h, h ∈ ahs ∧
        ∀ σ', Extends (eraseAcc σ) σ' → tmTySubst (substOf σ') (eraseTm h') = eraseTm h
  | [], _, _, _, acc, σ, hacc, hm => by
    simp only [matchHypsG, Option.some.injEq] at hm; subst hm
    exact ⟨Extends.refl _, hacc, fun _ h => absurd h List.not_mem_nil⟩
  | h' :: rest, ahs, hyhs, hahs, acc, σ, hacc, hm => by
    simp only [matchHypsG] at hm
    cases h1 : matchHypAnyG h' ahs acc with
    | none => simp only [h1] at hm; cases hm
    | some acc1 =>
      simp only [h1] at hm
      have hh' := hyhs h' List.mem_cons_self
      obtain ⟨hExt1, hAcc1, h0, hh0, hSub1⟩ := matchHypAnyG_sound hg h' hh'.1 hh'.2 ahs hahs hacc h1
      obtain ⟨hExt2, hAcc2, hSubRest⟩ := matchHypsG_sound hg rest ahs
        (fun x hx => hyhs x (List.mem_cons_of_mem _ hx)) hahs hAcc1 hm
      refine ⟨hExt1.trans hExt2, hAcc2, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨h0, hh0, fun σ' hσ' => hSub1 σ' (hExt2.trans hσ')⟩
      · exact hSubRest x hx

/-- Check whether `y` covers `a` directly by id (fast `O(1)` path) or by polymorphic type
instantiation (`tmTyMatchG` + `matchHypsG`), supporting BOTH hypothesis-free and multi-hypothesis
sequents! -/
def coversSemF (y : XFThm) (a : XFAx) : Bool :=
  (y.c.id == a.c.id && y.hs.all fun h' => a.hs.any fun h => h'.id == h.id) ||
  match tmTyMatchG y.c a.c [] with
  | some acc => (matchHypsG y.hs a.hs acc).isSome
  | none => false

theorem coversSemF_sound {sy sa g : Store} (hg : StoreOk g) {y : XFThm} {a : XFAx}
    (hy : XFThmOk sy g y) (ha : XFAxOk sa g a) (hc : coversSemF y a = true) :
    CoversF (forgetThm y.th) (forgetAx a.ax) := by
  simp only [coversSemF, Bool.or_eq_true, Bool.and_eq_true] at hc
  rcases hc with ⟨hcid, hhs⟩ | hpoly
  · -- Exact match: use `σ0`!
    refine ⟨σ0, ?_, ?_⟩
    · have he := (id_eq_iff hg hy.1 ha.1).mp (eq_of_beq hcid)
      show tmTySubst σ0 (forgetAll y.th.concl) = forgetAll a.ax.concl
      rw [← hy.2.1, ← ha.2.1, ← he, tmTySubst_σ0_of_erased (eraseTm_idem _)]
    · intro h hm
      simp only [forgetThm, List.mem_map] at hm
      obtain ⟨h0, hh0, rfl⟩ := hm
      have hz := List.mem_iff_getElem.mp hh0
      obtain ⟨k, hk, rfl⟩ := hz
      have hk' : k < y.hs.length := by rw [hy.2.2.1]; exact hk
      have hp : (y.hs[k], y.th.hyps[k]) ∈ y.hs.zip y.th.hyps := by
        rw [List.mem_iff_getElem]
        exact ⟨k, by simp; omega, by simp⟩
      obtain ⟨hyi, hye⟩ := hy.2.2.2.1 _ hp
      simp only [List.all_eq_true, List.any_eq_true, beq_iff_eq] at hhs
      obtain ⟨ha1, hha1, hid⟩ := hhs y.hs[k] (List.getElem_mem hk')
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hha1
      have hj' : j < a.ax.hyps.length := by rw [← ha.2.2.1]; exact hj
      have hp' : (a.hs[j], a.ax.hyps[j]) ∈ a.hs.zip a.ax.hyps := by
        rw [List.mem_iff_getElem]
        exact ⟨j, by simp; omega, by simp⟩
      obtain ⟨hai, hae⟩ := ha.2.2.2.1 _ hp'
      have he := (id_eq_iff hg hyi hai).mp hid
      rw [← hye, tmTySubst_σ0_of_erased (eraseTm_idem _), he, hae]
      exact List.mem_map_of_mem (List.getElem_mem hj')
  · -- Polymorphic type-instantiation match (with arbitrary hypotheses `y.hs`)
    cases hcm : tmTyMatchG y.c a.c [] with
    | none => simp only [hcm] at hpoly; cases hpoly
    | some acc =>
      simp only [hcm] at hpoly
      obtain ⟨σ, hσ⟩ := Option.isSome_iff_exists.mp hpoly
      have hfP : eraseTm y.c = forgetAll y.c := by
        calc eraseTm y.c = forgetAll y.th.concl := hy.2.1
          _ = forgetAll (forgetAll y.th.concl) := (forgetAll_idem _).symm
          _ = forgetAll (eraseTm y.c) := by rw [hy.2.1]
          _ = forgetAll y.c := forgetAll_eraseTm _
      have hfT : eraseTm a.c = forgetAll a.c := by
        calc eraseTm a.c = forgetAll a.ax.concl := ha.2.1
          _ = forgetAll (forgetAll a.ax.concl) := (forgetAll_idem _).symm
          _ = forgetAll (eraseTm a.c) := by rw [ha.2.1]
          _ = forgetAll a.c := forgetAll_eraseTm _
      obtain ⟨_, hAcc1, hSubC⟩ := tmTyMatchG_sound hg y.c a.c hy.1 ha.1 hfP hfT [] acc
        (fun _ hm => absurd hm List.not_mem_nil) hcm
      have hyhsOk : ∀ h', h' ∈ y.hs → tmImage g h' ∧ eraseTm h' = forgetAll h' := by
        intro h' hh'
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hh'
        have hk' : k < y.th.hyps.length := by rw [← hy.2.2.1]; exact hk
        have hp : (y.hs[k], y.th.hyps[k]) ∈ y.hs.zip y.th.hyps := by
          rw [List.mem_iff_getElem]; exact ⟨k, by simp; omega, by simp⟩
        obtain ⟨hi, he⟩ := hy.2.2.2.1 _ hp
        exact ⟨hi, by calc eraseTm y.hs[k] = forgetAll y.th.hyps[k] := he
          _ = forgetAll (forgetAll y.th.hyps[k]) := (forgetAll_idem _).symm
          _ = forgetAll (eraseTm y.hs[k]) := by rw [he]
          _ = forgetAll y.hs[k] := forgetAll_eraseTm _⟩
      have hahsOk : ∀ h, h ∈ a.hs → tmImage g h ∧ eraseTm h = forgetAll h := by
        intro h hh
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hh
        have hj' : j < a.ax.hyps.length := by rw [← ha.2.2.1]; exact hj
        have hp : (a.hs[j], a.ax.hyps[j]) ∈ a.hs.zip a.ax.hyps := by
          rw [List.mem_iff_getElem]; exact ⟨j, by simp; omega, by simp⟩
        obtain ⟨hi, he⟩ := ha.2.2.2.1 _ hp
        exact ⟨hi, by calc eraseTm a.hs[j] = forgetAll a.ax.hyps[j] := he
          _ = forgetAll (forgetAll a.ax.hyps[j]) := (forgetAll_idem _).symm
          _ = forgetAll (eraseTm a.hs[j]) := by rw [he]
          _ = forgetAll a.hs[j] := forgetAll_eraseTm _⟩
      obtain ⟨hExt2, _, hSubHs⟩ := matchHypsG_sound hg y.hs a.hs hyhsOk hahsOk hAcc1 hσ
      refine ⟨substOf (eraseAcc σ), ?_, ?_⟩
      · show tmTySubst (substOf (eraseAcc σ)) (forgetAll y.th.concl) = forgetAll a.ax.concl
        rw [← hy.2.1, ← ha.2.1]
        exact hSubC (eraseAcc σ) hExt2
      · intro h hm
        simp only [forgetThm, List.mem_map] at hm
        obtain ⟨h0, hh0, rfl⟩ := hm
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hh0
        have hk' : k < y.hs.length := by rw [hy.2.2.1]; exact hk
        have hp : (y.hs[k], y.th.hyps[k]) ∈ y.hs.zip y.th.hyps := by
          rw [List.mem_iff_getElem]; exact ⟨k, by simp; omega, by simp⟩
        obtain ⟨_, hye⟩ := hy.2.2.2.1 _ hp
        obtain ⟨ha1, hha1, hsub⟩ := hSubHs y.hs[k] (List.getElem_mem hk')
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hha1
        have hj' : j < a.ax.hyps.length := by rw [← ha.2.2.1]; exact hj
        have hp' : (a.hs[j], a.ax.hyps[j]) ∈ a.hs.zip a.ax.hyps := by
          rw [List.mem_iff_getElem]; exact ⟨j, by simp; omega, by simp⟩
        obtain ⟨_, hae⟩ := ha.2.2.2.1 _ hp'
        rw [← hye, hsub (eraseAcc σ) (Extends.refl _), hae]
        exact List.mem_map_of_mem (List.getElem_mem hj')

/-- Check whether `a` is an equality `|- c = rhs` matching a `cdef c F` in `Dx` (up to type
instantiation). -/
def isCdefEqF (dm : DagMaps) (a : XFAx) : Bool :=
  match a.c with
  | .mk _ (.app (.mk _ (.app (.mk _ (.const eqN .undef _)) (.mk _ (.const c .undef _)) _)) rhs _) =>
    if eqN == eqName then
      match dm.cMap.get? c with
      | some F => F.id == rhs.id || (tmTyMatchG F rhs []).isSome
      | none => false
    else false
  | _ => false

private theorem wt_app_inv0 {Γ f a ty T} (w : Wt Γ (.mk 0 (.app f a ty)) T) :
    T = ty ∧ ∃ dom iArr, Nonempty (Wt Γ f (arrowAt iArr dom ty)) ∧ Nonempty (Wt Γ a dom) := by
  generalize hu : Term.mk 0 (.app f a ty) = u at w
  cases w with
  | app _ _ _ dom _ iArr _ wf wa => cases hu; exact ⟨rfl, dom, iArr, ⟨wf⟩, ⟨wa⟩⟩
  | _ => cases hu

private theorem wt_const_inv0 {Γ n p ty T} (w : Wt Γ (.mk 0 (.const n p ty)) T) : T = ty := by
  generalize hu : Term.mk 0 (.const n p ty) = u at w
  cases w with
  | const _ _ _ _ _ => cases hu; rfl
  | _ => cases hu

theorem isCdefEqF_sound {sa g : Store} (hg : StoreOk g) {Dx : List LinkDefX}
    (hDx : ∀ d, d ∈ Dx → LinkDefXOk g d) {a : XFAx} (ha : XFAxOk sa g a)
    (h : isCdefEqF (dagMapsOf Dx) a = true) :
    ∃ c F, LinkDef.cdef c F ∈ eLD Dx ∧
      CoversF ([], semEqTerm (.mk 0 (.const c .undef F.typeOf)) F F.typeOf) (forgetAx a.ax) := by
  have hae := ha.2.1
  have hai := ha.1
  cases hac : a.c with
  | mk i k =>
    rw [hac] at hae hai
    simp only [isCdefEqF, hac] at h
    cases k with
    | app f1 rhs ty =>
      cases f1 with
      | mk i1 k1 =>
        cases k1 with
        | app eqC lhs ty1 =>
          cases eqC with
          | mk i2 k2 =>
            cases k2 with
            | const eqN eqP eqTy =>
              cases eqP with
              | «def» _ => simp at h
              | abs _ _ => simp at h
              | rep _ _ => simp at h
              | undef =>
                cases lhs with
                | mk i3 k3 =>
                  cases k3 with
                  | const c cP cTy =>
                    cases cP with
                    | «def» _ => simp at h
                    | abs _ _ => simp at h
                    | rep _ _ => simp at h
                    | undef =>
                      dsimp only at h
                      by_cases heqN : (eqN == eqName) = true
                      · simp only [heqN, ite_true] at h
                        have heqN' := eq_of_beq heqN; subst heqN'
                        cases hm : (dagMapsOf Dx).cMap.get? c with
                        | none => simp only [hm] at h; cases h
                        | some F =>
                          simp only [hm] at h
                          have hmem := dagMapsOf_cdef_mem Dx hm
                          have hFi := (hDx _ hmem).1
                          have hFf := (hDx _ hmem).2.1
                          obtain ⟨wa⟩ := ha.2.2.2.2.2.1
                          have wFA : Wt [] (eraseTm (.mk i (.app (.mk i1 (.app (.mk i2 (.const eqName .undef eqTy)) (.mk i3 (.const c .undef cTy)) ty1)) rhs ty))) (boolAt 0) := by
                            rw [hae, ← forgetAll_eraseTm]
                            exact forgetAllWt wa
                          simp only [eraseTm, eraseTKind, eraseCProv] at wFA
                          obtain ⟨hBoolTy, dom, iArr1, ⟨wf1⟩, ⟨wrhs⟩⟩ := wt_app_inv0 wFA
                          obtain ⟨hTy1Eq, dom2, iArr2, ⟨weq⟩, ⟨wlhs⟩⟩ := wt_app_inv0 wf1
                          have hEqTyEq := wt_const_inv0 weq
                          have hCTyEq := wt_const_inv0 wlhs
                          have htyR : eraseTy rhs.typeOf = dom := by
                            rw [← typeOf_erase]; exact wt_typeOf wrhs
                          have hnode := hg.tmOk _ hai
                          have hnode1 := hg.tmOk _ hnode.1
                          have hnode2 := hg.tmOk _ hnode1.1
                          have hinstEq := hnode2.2.2
                          simp only [InstE, genTyE, primPat, beq_self_eq_true, ite_true,
                            patArrow, patVar, patBool] at hinstEq
                          obtain ⟨σeq, hσeq⟩ := hinstEq
                          simp only [tySubst, tySubstList] at hσeq
                          have hEqSig : HolType.mk 0 (TyKind.op arrowName TyProv.undef
                              [σeq "a", HolType.mk 0 (TyKind.op arrowName TyProv.undef
                                [σeq "a", HolType.mk 0 (TyKind.op boolName TyProv.undef [])])]) =
                              arrowAt iArr2 dom2 (arrowAt iArr1 dom (eraseTy ty)) := by
                            rw [hσeq, ← hEqTyEq, hTy1Eq]
                          simp only [arrowAt, HolType.mk.injEq, TyKind.op.injEq,
                            List.cons.injEq] at hEqSig
                          have hdom : dom2 = dom :=
                            hEqSig.2.2.2.1.symm.trans hEqSig.2.2.2.2.1.2.2.2.1
                          have hi1 : iArr1 = 0 := hEqSig.2.2.2.2.1.1.symm
                          have hi2 : iArr2 = 0 := hEqSig.1.symm
                          rw [hdom] at hEqTyEq hCTyEq
                          rw [hi1] at hTy1Eq
                          rw [hi2] at hEqTyEq
                          have hTyEq : eraseTy ty = boolAt 0 := hBoolTy.symm
                          have hCTy' : eraseTy cTy = dom := hCTyEq.symm
                          have hTy1' : eraseTy ty1 = arrowAt 0 dom (boolAt 0) := by
                            rw [← hTy1Eq, hTyEq]
                          have hEqTy' : eraseTy eqTy = arrowAt 0 dom (arrowAt 0 dom (boolAt 0)) := by
                            rw [← hEqTyEq, hTy1']
                          simp only [Bool.or_eq_true, beq_iff_eq] at h
                          rcases h with hfid | hmatch
                          · -- Exact match `F.id = rhs.id`
                            have heF := (id_eq_iff hg hFi hnode.2.1).mp hfid
                            have hdomF : dom = (eraseTm F).typeOf := by
                              rw [← htyR, ← typeOf_erase, ← heF]
                            subst hdomF
                            refine ⟨c, eraseTm F, List.mem_map_of_mem (f := LinkDefX.erase) hmem,
                              σ0, ?_, fun _ hm' => by cases hm'⟩
                            have hEq : semEqTerm (.mk 0 (.const c .undef (eraseTm F).typeOf)) (eraseTm F) (eraseTm F).typeOf =
                                eraseTm (.mk i (.app (.mk i1 (.app (.mk i2 (.const eqName .undef eqTy)) (.mk i3 (.const c .undef cTy)) ty1)) rhs ty)) := by
                              simp [semEqTerm, eraseTm, eraseTKind, eraseCProv, heF, hTyEq, hCTy', hTy1', hEqTy']
                            show tmTySubst σ0 _ = forgetAll a.ax.concl
                            rw [← hae, ← hEq, tmTySubst_σ0_of_erased]
                            simp [semEqTerm, eraseTm, eraseTKind, eraseCProv, eraseTm_idem,
                              typeOf_erase, eraseTy_idem, arrowAt, boolAt, eraseTy,
                              eraseTyKind, eraseTyProv, eraseTyList]
                          · -- Type-instantiation match `tmTyMatchG F rhs [] = some σ`
                            obtain ⟨σ, hσ⟩ := Option.isSome_iff_exists.mp hmatch
                            have hfR : eraseTm rhs = forgetAll rhs := by
                              have h1 : forgetAll (eraseTm (.mk i (.app (.mk i1 (.app (.mk i2 (.const eqName .undef eqTy)) (.mk i3 (.const c .undef cTy)) ty1)) rhs ty))) =
                                  eraseTm (.mk i (.app (.mk i1 (.app (.mk i2 (.const eqName .undef eqTy)) (.mk i3 (.const c .undef cTy)) ty1)) rhs ty)) := by
                                rw [hae, forgetAll_idem]
                              simp only [eraseTm, eraseTKind, forgetAll, Term.mk.injEq,
                                TKind.app.injEq] at h1
                              exact h1.2.2.1.symm.trans (forgetAll_eraseTm rhs)
                            have hfF' : eraseTm F = forgetAll F := by
                              rw [← hFf, forgetAll_eraseTm]
                            obtain ⟨_, _, hSub⟩ := tmTyMatchG_sound hg F rhs hFi hnode.2.1 hfF' hfR [] σ
                              (fun _ hm' => absurd hm' List.not_mem_nil) hσ
                            have hFsub := hSub (eraseAcc σ) (Extends.refl _)
                            have hTySub : ∀ (σ' : String → HolType) (t : Term),
                                (tmTySubst σ' t).typeOf = tySubst σ' t.typeOf := fun _ t => by
                              cases t with | mk _ k => cases k <;> rfl
                            have hTsub : tySubst (substOf (eraseAcc σ)) (eraseTm F).typeOf = dom := by
                              rw [← hTySub, hFsub, typeOf_erase, htyR]
                            refine ⟨c, eraseTm F, List.mem_map_of_mem (f := LinkDefX.erase) hmem,
                              substOf (eraseAcc σ), ?_, fun _ hm' => by cases hm'⟩
                            show tmTySubst (substOf (eraseAcc σ)) _ = forgetAll a.ax.concl
                            rw [← hae, tmTySubst_semEq]
                            simp only [semEqTerm, tmTySubst, hTsub, hFsub, eraseTm, eraseTKind,
                              eraseCProv, hEqTy', hTy1', hCTy', hTyEq]
                      · simp only [heqN] at h; cases h
                  | _ => simp at h
            | _ => simp at h
        | _ => simp at h
    | _ => simp at h

/-! ## Indexing earlier exports and validating articles -/

structure SemIdx where
  byId : HashMap Nat (List XFThm) := {}
  bySkel : HashMap UInt64 (List XFThm) := {}

def addSemIdx (idx : SemIdx) (l : List XFThm) : SemIdx :=
  l.foldl (fun m y =>
    let byId := m.byId.insert y.c.id (y :: m.byId.getD y.c.id [])
    let k := skelKey y.c
    let bySkel := m.bySkel.insert k (y :: m.bySkel.getD k [])
    { byId, bySkel }) idx

def SemIdxOk (g : Store) (idx : SemIdx) (prev : List Thm) : Prop :=
  (∀ k y, y ∈ idx.byId.getD k [] → ∃ sy, y.th ∈ prev ∧ XFThmOk sy g y) ∧
  (∀ k y, y ∈ idx.bySkel.getD k [] → ∃ sy, y.th ∈ prev ∧ XFThmOk sy g y)

theorem SemIdxOk.empty (g : Store) : SemIdxOk g {} [] :=
  ⟨fun _ _ h => by simp at h, fun _ _ h => by simp at h⟩

theorem SemIdxOk.insert {s g : Store} {idx : SemIdx} {prev : List Thm} {y : XFThm}
    (h : SemIdxOk g idx prev) (hy : XFThmOk s g y) :
    SemIdxOk g
      { byId := idx.byId.insert y.c.id (y :: idx.byId.getD y.c.id []),
        bySkel := idx.bySkel.insert (skelKey y.c) (y :: idx.bySkel.getD (skelKey y.c) []) }
      (prev ++ [y.th]) := by
  refine ⟨fun k y' hy' => ?_, fun k y' hy' => ?_⟩
  · rw [HashMap.getD_insert] at hy'
    split at hy'
    · rcases List.mem_cons.mp hy' with rfl | hy'
      · exact ⟨s, List.mem_append_right _ List.mem_cons_self, hy⟩
      · obtain ⟨sy, hp, hok⟩ := h.1 _ y' hy'
        exact ⟨sy, List.mem_append_left _ hp, hok⟩
    · obtain ⟨sy, hp, hok⟩ := h.1 k y' hy'
      exact ⟨sy, List.mem_append_left _ hp, hok⟩
  · rw [HashMap.getD_insert] at hy'
    split at hy'
    · rcases List.mem_cons.mp hy' with rfl | hy'
      · exact ⟨s, List.mem_append_right _ List.mem_cons_self, hy⟩
      · obtain ⟨sy, hp, hok⟩ := h.2 _ y' hy'
        exact ⟨sy, List.mem_append_left _ hp, hok⟩
    · obtain ⟨sy, hp, hok⟩ := h.2 k y' hy'
      exact ⟨sy, List.mem_append_left _ hp, hok⟩

theorem addSemIdx_ok {s g : Store} : (l : List XFThm) → ∀ {idx : SemIdx} {prev : List Thm},
    SemIdxOk g idx prev → (∀ y, y ∈ l → XFThmOk s g y) →
    SemIdxOk g (addSemIdx idx l) (prev ++ l.map XFThm.th)
  | [], idx, prev, h, _ => by simpa [addSemIdx] using h
  | y :: ys, idx, prev, h, hl => by
    have h1 := h.insert (hl y List.mem_cons_self)
    have h2 := addSemIdx_ok ys h1 (fun y' hy' => hl y' (List.mem_cons_of_mem _ hy'))
    simpa [addSemIdx] using h2

def axResolvedF (dm : DagMaps) (idx : SemIdx) (a : XFAx) : Bool :=
  (idx.byId.getD a.c.id []).any (fun y => coversSemF y a) ||
  (idx.bySkel.getD (skelKey a.c) []).any (fun y => coversSemF y a) ||
  isCdefEqF dm a

def valFastSem (dm : DagMaps) : SemIdx → List (List XFThm) → Option (List XFAx)
  | _, [] => some []
  | idx, l :: ls =>
    if l.all (fun y => defsInDagF dm y.defs) then
      match valFastSem dm (addSemIdx idx l) ls with
      | some u =>
        some (l.flatMap (fun y => y.axs.filter fun a => !(axResolvedF dm idx a)) ++ u)
      | none => none
    else none

theorem valFastSem_sound {g : Store} (hg : StoreOk g) {Dx : List LinkDefX}
    (hDx : ∀ d, d ∈ Dx → LinkDefXOk g d) :
    (ls : List (List XFThm)) → (rs : List Report) → ∀ {idx : SemIdx} {prev : List Thm} {u : List XFAx},
    SemIdxOk g idx prev →
    (∀ l, l ∈ ls → ∃ s, StoreOk s ∧ ∀ y, y ∈ l → XFThmOk s g y) →
    ls.map (List.map XFThm.th) = rs.map Report.exports →
    valFastSem (dagMapsOf Dx) idx ls = some u →
    ∀ Open : List (List Term × Term), (∀ a, a ∈ u → forgetAx a.ax ∈ Open) →
    SemLinkedFrom (eLD Dx) Open prev rs
  | [], [], _, _, _, _, _, _, _, _, _ => trivial
  | [], _ :: _, _, _, _, _, _, hm, _, _, _ => by simp at hm
  | _ :: _, [], _, _, _, _, _, hm, _, _, _ => by simp at hm
  | l :: ls, r :: rs, idx, prev, u, hidx, hok, hm, hv, Open, hOpen => by
    simp only [List.map_cons, List.cons.injEq] at hm
    obtain ⟨hl, hrs⟩ := hm
    simp only [valFastSem] at hv
    split at hv
    · rename_i hall
      split at hv
      · rename_i u' hu'
        cases hv
        obtain ⟨s, hs, hokl⟩ := hok l List.mem_cons_self
        have hidx' := addSemIdx_ok l hidx hokl
        rw [hl] at hidx'
        have hrest := valFastSem_sound hg hDx ls rs hidx'
          (fun l' hl' => hok l' (List.mem_cons_of_mem _ hl')) hrs hu' Open
          (fun a ha => hOpen a (List.mem_append_right _ ha))
        refine ⟨fun th hth => ?_, hrest⟩
        rw [← hl] at hth
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hth
        have hy' := hokl y hy
        refine ⟨fun d hd => ?_, fun a ha => ?_⟩
        · rw [← hy'.2.2.2.2.2.1] at hd
          obtain ⟨xd, hxd, rfl⟩ := List.mem_map.mp hd
          exact defsInDagF_sound hg hDx y.defs hy'.2.2.2.2.2.2.2
            (List.all_eq_true.mp hall y hy) xd hxd
        · rw [← hy'.2.2.2.2.1] at ha
          obtain ⟨xa, hxa, rfl⟩ := List.mem_map.mp ha
          have hxa' := hy'.2.2.2.2.2.2.1 xa hxa
          refine ⟨hxa'.2.2.2.2.1, ?_⟩
          by_cases hres : axResolvedF (dagMapsOf Dx) idx xa = true
          · simp only [axResolvedF, Bool.or_eq_true, List.any_eq_true] at hres
            rcases hres with (⟨y', hy', hcov⟩ | ⟨y', hy', hcov⟩) | hcdef
            · obtain ⟨sy', hmem', hok'⟩ := hidx.1 _ y' hy'
              exact Or.inr (Or.inl ⟨y'.th, hmem', coversSemF_sound hg hok' hxa' hcov⟩)
            · obtain ⟨sy', hmem', hok'⟩ := hidx.2 _ y' hy'
              exact Or.inr (Or.inl ⟨y'.th, hmem', coversSemF_sound hg hok' hxa' hcov⟩)
            · exact Or.inr (Or.inr (isCdefEqF_sound hg hDx hxa' hcdef))
          · left
            refine hOpen xa (List.mem_append_left _ (List.mem_flatMap.mpr ⟨y, hy, ?_⟩))
            simp only [List.mem_filter]
            exact ⟨hxa, by simpa using hres⟩
      · cases hv
    · cases hv

theorem valFastSem_mem {dm : DagMaps} : (ls : List (List XFThm)) →
    ∀ {idx : SemIdx} {u : List XFAx}, valFastSem dm idx ls = some u →
    ∀ a, a ∈ u → ∃ l, l ∈ ls ∧ ∃ y, y ∈ l ∧ a ∈ y.axs
  | [], _, u, h => by
    simp only [valFastSem, Option.some.injEq] at h; subst h
    intro _ ha; exact absurd ha List.not_mem_nil
  | l :: ls, idx, u, h => by
    simp only [valFastSem] at h
    split at h
    · split at h
      · rename_i u' hu'
        cases h
        intro a ha
        rcases List.mem_append.mp ha with ha | ha
        · obtain ⟨y, hy, ha⟩ := List.mem_flatMap.mp ha
          exact ⟨l, List.mem_cons_self, y, hy, (List.mem_filter.mp ha).1⟩
        · obtain ⟨l', hl', y, hy, hay⟩ := valFastSem_mem ls hu' a ha
          exact ⟨l', List.mem_cons_of_mem _ hl', y, hy, hay⟩
      · cases h
    · cases h

/-! ## Building the unified DAG from transferred exports -/

/-- Key for an untrusted topological sort of both constant definitions and type definitions. -/
inductive DefKey where
  | c (n : OTName)
  | t (tn : OTName)
  deriving DecidableEq, Hashable

instance : LawfulHashable DefKey where
  hash_eq _ _ h := by rw [eq_of_beq h]

/-- Map each `DefKey` to its first recorded `LinkDefX`. -/
def defXMapOf (ls : List (List XFThm)) : HashMap DefKey LinkDefX :=
  (allXFDefs ls).foldl (fun m d => match d with
    | .cdef n rhs _ =>
      if m.contains (.c n) then m else m.insert (.c n) (.cdef n rhs)
    | .tdef tn a r vs pred _ _ =>
      if m.contains (.t tn) then m else m.insert (.t tn) (.tdef tn a r vs pred)) {}

theorem foldl_defXMap_get {m : HashMap DefKey LinkDefX} : (ds : List XFDef) → ∀ {k e},
    (ds.foldl (fun m d => match d with
      | .cdef n rhs _ => if m.contains (.c n) then m else m.insert (.c n) (.cdef n rhs)
      | .tdef tn a r vs pred _ _ =>
        if m.contains (.t tn) then m else m.insert (.t tn) (.tdef tn a r vs pred)) m).get? k = some e →
    m.get? k = some e ∨
      (∃ n rhs o, e = .cdef n rhs ∧ XFDef.cdef n rhs o ∈ ds) ∨
      (∃ tn a r vs pred wd o, e = .tdef tn a r vs pred ∧ XFDef.tdef tn a r vs pred wd o ∈ ds)
  | [], _, _, h => Or.inl h
  | d :: ds, k, e, h => by
    simp only [List.foldl_cons] at h
    rcases foldl_defXMap_get ds h with h | ⟨n, rhs, o, rfl, hm⟩ | ⟨tn, a, r, vs, pred, wd, o, rfl, hm⟩
    · cases d with
      | cdef n' rhs' o' =>
        simp only at h
        split at h
        · exact Or.inl h
        · rw [HashMap.get?_insert] at h
          split at h
          · cases h; exact Or.inr (Or.inl ⟨n', rhs', o', rfl, List.mem_cons_self⟩)
          · exact Or.inl h
      | tdef tn' a' r' vs' pred' wd' o' =>
        simp only at h
        split at h
        · exact Or.inl h
        · rw [HashMap.get?_insert] at h
          split at h
          · cases h; exact Or.inr (Or.inr ⟨tn', a', r', vs', pred', wd', o', rfl, List.mem_cons_self⟩)
          · exact Or.inl h
    · exact Or.inr (Or.inl ⟨n, rhs, o, rfl, List.mem_cons_of_mem _ hm⟩)
    · exact Or.inr (Or.inr ⟨tn, a, r, vs, pred, wd, o, rfl, List.mem_cons_of_mem _ hm⟩)

def linkDefListX (ls : List (List XFThm)) (order : List DefKey) : List LinkDefX :=
  let dm := defXMapOf ls
  order.filterMap dm.get?

theorem linkDefListX_ok {g : Store} {ls : List (List XFThm)}
    (hok : ∀ l, l ∈ ls → ∃ s, StoreOk s ∧ ∀ x, x ∈ l → XFThmOk s g x)
    (order : List DefKey) : ∀ d, d ∈ linkDefListX ls order → LinkDefXOk g d := by
  intro d hd
  simp only [linkDefListX, List.mem_filterMap] at hd
  obtain ⟨k, _, hk⟩ := hd
  rcases foldl_defXMap_get (allXFDefs ls) hk with h | ⟨n, rhs, o, rfl, hm⟩ | ⟨tn, a, r, vs, pred, wd, o, rfl, hm⟩
  · simp at h
  · obtain ⟨s, _, hxdef⟩ := allXFDefs_ok hok _ hm
    simp only [XFDefOk] at hxdef
    obtain ⟨origRhs, rfl, hdok, hri, hre⟩ := hxdef
    exact ⟨hri, by rw [hre, forgetAll_idem], by rw [hre]; exact cdefE_forgetAll hdok.cdef_inv.2⟩
  · obtain ⟨s, _, hxdef⟩ := allXFDefs_ok hok _ hm
    simp only [XFDefOk] at hxdef
    obtain ⟨origPred, wit, waxs, ow, rfl, hdok, hpi, hpe, _, _⟩ := hxdef
    exact ⟨hpi, by rw [hpe, forgetAll_idem], by rw [hpe]; exact tdefE_forgetAll hdok.tdef_inv.2.1⟩

/-! ## Top-level semantic fast linker -/

def initXFS : XFS := { g := Store.empty {}, mT := {}, mF := {} }

def linkCheckSemX (Dx : List LinkDefX) (ls : List (List XFThm)) : Except String (List XFAx) :=
  match dagWFG {} {} Dx with
  | none =>
    .error "the unified definition DAG is not well formed (cycle, duplicate/primitive name, or instance mismatch)"
  | some sm =>
    if !(ls.all fun l => l.all fun y => instSigTmB sm y.c && y.hs.all (instSigTmB sm)) then
      .error "a defined constant occurs in an export at a type that is not an instance of its defining type"
    else
      match valFastSem (dagMapsOf Dx) {} ls with
      | some u => .ok u
      | none => .error "an export records a constant or type definition that disagrees with the unified DAG"

/-- Transfer all articles with full provenance erasure (`forgetTy` + `forgetC`), construct the
unified `cdef` + `tdef` DAG in the given order, and validate. -/
def linkFastSem (rs : List Report) (order : List (List XFThm) → List DefKey) :
    Except String (List LinkDefX × List (List XFThm) × List XFAx) :=
  match xfReports rs initXFS with
  | .error e _ => .error e
  | .ok ls _ =>
    let Dx := linkDefListX ls (order ls)
    match linkCheckSemX Dx ls with
    | .ok u => .ok (Dx, ls, u)
    | .error e => .error e

/-- Soundness of `linkFastSem`: every export of every article holds in `linkModel (eLD Dx) V`
given that the returned open axioms do, AND every defined or primitive constant occurring in any
export conclusion or hypothesis is a type instance of its DAG / primitive generic type
(`InstSigTm (sigOf (eLD Dx))`). Handles both `cdef` and `tdef` (`defineTypeOp`). -/
theorem linkFastSem_sound {arts : List (String × Report)}
    (hchk : ∀ p, p ∈ arts → checkText p.1 = .ok p.2)
    {order : List (List XFThm) → List DefKey}
    {Dx : List LinkDefX} {ls : List (List XFThm)} {u : List XFAx}
    (h : linkFastSem (arts.map Prod.snd) order = .ok (Dx, ls, u)) (V : NeVar)
    (hOpen : Sat (u.map fun a => forgetAx a.ax) (linkModel (eLD Dx) V)) :
    LinkDAGWF [] [] (eLD Dx) ∧
    (∀ p, p ∈ arts → ∀ th, th ∈ p.2.exports →
      Sat [(th.hyps.map eraseTm, eraseTm th.concl)] (linkModel (eLD Dx) V) ∧
      Sat [forgetThm th] (linkModel (eLD Dx) V)) ∧
    (∀ p, p ∈ arts → ∀ th, th ∈ p.2.exports →
      InstSigTm (sigOf (eLD Dx)) (forgetAll th.concl) ∧
      ∀ hyp, hyp ∈ th.hyps → InstSigTm (sigOf (eLD Dx)) (forgetAll hyp)) := by
  simp only [linkFastSem] at h
  split at h; · cases h
  rename_i ls' xs hx
  simp only [linkCheckSemX] at h
  cases hdag : dagWFG {} {} (linkDefListX ls' (order ls')) with
  | none => simp only [hdag] at h; cases h
  | some sm =>
    simp only [hdag] at h
    by_cases hinst : (!ls'.all fun l => l.all fun y => instSigTmB sm y.c && y.hs.all (instSigTmB sm)) = true
    · simp only [hinst, ite_true] at h; cases h
    simp only [hinst, Bool.false_eq_true, ite_false] at h
    cases hval : valFastSem (dagMapsOf (linkDefListX ls' (order ls'))) {} ls' with
    | none => simp only [hval] at h; cases h
    | some u' =>
      simp only [hval, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      have hrs : ∀ r, r ∈ arts.map Prod.snd → ∃ s, StoreOk s ∧ ∀ th, th ∈ r.exports → ThmOk s th := by
        intro r hr
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
        exact checkText_store (hchk p hp)
      obtain ⟨hg, _, hok, hm⟩ := xfReports_ok _ hrs (empty_storeOk {}) hx
      have hDxOk := linkDefListX_ok hok (order ls')
      obtain ⟨hwf, rfl⟩ := dagWFG_sound _ hDxOk
        (fun _ h' => absurd h' List.not_mem_nil) (fun _ h' => absurd h' List.not_mem_nil) hdag
      have hlink := valFastSem_sound hg hDxOk ls' (arts.map Prod.snd) (SemIdxOk.empty xs.g) hok hm hval
        (u'.map fun a => forgetAx a.ax) (fun a ha => List.mem_map_of_mem ha)
      have hinstAll : ls'.all (fun l => l.all fun y =>
          instSigTmB (sigMapOf (linkDefListX ls' (order ls'))) y.c &&
          y.hs.all (instSigTmB (sigMapOf (linkDefListX ls' (order ls'))))) = true := by
        simpa using hinst
      have haxB : ∀ p, p ∈ arts → ∀ th, th ∈ p.2.exports → ∀ a, a ∈ th.axioms →
          IsBool (eraseTm a.concl) ∧ ∀ x, x ∈ a.hyps.map eraseTm → IsBool x := by
        intro p hp th hth a ha
        have hrMem : p.2 ∈ arts.map Prod.snd := List.mem_map_of_mem hp
        have ⟨l, hl, hlm⟩ : ∃ l, l ∈ ls' ∧ l.map XFThm.th = p.2.exports := by
          have : p.2.exports ∈ ls'.map (List.map XFThm.th) := hm ▸ List.mem_map_of_mem hrMem
          exact List.mem_map.mp this
        obtain ⟨s, _, hokl⟩ := hok l hl
        rw [← hlm] at hth
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hth
        have hy' := hokl y hy
        rw [← hy'.2.2.2.2.1] at ha
        obtain ⟨xa, hxa, rfl⟩ := List.mem_map.mp ha
        exact (hy'.2.2.2.2.2.2.1 xa hxa).2.2.2.2.2
      have hInstExp : ∀ p, p ∈ arts → ∀ th, th ∈ p.2.exports →
          InstSigTm (sigOf (eLD (linkDefListX ls' (order ls')))) (forgetAll th.concl) ∧
          ∀ hyp, hyp ∈ th.hyps →
            InstSigTm (sigOf (eLD (linkDefListX ls' (order ls')))) (forgetAll hyp) := by
        intro p hp th hth
        have hrMem : p.2 ∈ arts.map Prod.snd := List.mem_map_of_mem hp
        have ⟨l, hl, hlm⟩ : ∃ l, l ∈ ls' ∧ l.map XFThm.th = p.2.exports := by
          have : p.2.exports ∈ ls'.map (List.map XFThm.th) := hm ▸ List.mem_map_of_mem hrMem
          exact List.mem_map.mp this
        obtain ⟨s, _, hokl⟩ := hok l hl
        rw [← hlm] at hth
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hth
        have hy' := hokl y hy
        have hyInst := List.all_eq_true.mp (List.all_eq_true.mp hinstAll l hl) y hy
        simp only [Bool.and_eq_true, List.all_eq_true] at hyInst
        refine ⟨?_, fun hyp hhyp => ?_⟩
        · rw [← hy'.2.1]
          exact instSigTmB_sound _ y.c (by rw [hy'.2.1, forgetAll_idem]) hyInst.1
        · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hhyp
          have hk' : k < y.hs.length := by rw [hy'.2.2.1]; exact hk
          have hzMem : (y.hs[k], y.th.hyps[k]) ∈ y.hs.zip y.th.hyps := by
            rw [List.mem_iff_getElem]
            exact ⟨k, by simp; omega, by simp⟩
          obtain ⟨_, hye⟩ := hy'.2.2.2.1 _ hzMem
          rw [← hye]
          exact instSigTmB_sound _ y.hs[k] (by rw [hye, forgetAll_idem])
            (hyInst.2 _ (List.getElem_mem hk'))
      exact ⟨hwf, linked_sem_sat hwf V hOpen arts [] hchk haxB
        (fun _ h' => absurd h' List.not_mem_nil) hlink, hInstExp⟩

/-- Check that `Dx` does not redefine any HOL base constant (`T, F, ~, /\, \/, ==>, !, ?, @`). -/
def noBaseRedefB : List LinkDefX → Bool
  | [] => true
  | .cdef c _ :: rest => !(baseNames.contains c) && noBaseRedefB rest
  | .tdef _ a r _ _ :: rest => !(baseNames.contains a) && !(baseNames.contains r) && noBaseRedefB rest

theorem noBaseRedefB_sound : (Dx : List LinkDefX) → noBaseRedefB Dx = true → NoBaseRedef (eLD Dx)
  | [], _, _, hm => absurd hm List.not_mem_nil
  | .cdef c _ :: rest, h, m, hm => by
      simp only [noBaseRedefB, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
        decide_eq_false_iff_not] at h
      simp only [eLD, List.map_cons, LinkDefX.erase, definedConsts, List.mem_cons] at hm
      rcases hm with rfl | hm
      · exact h.1
      · exact noBaseRedefB_sound rest h.2 m hm
  | .tdef _ a r _ _ :: rest, h, m, hm => by
      simp only [noBaseRedefB, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
        decide_eq_false_iff_not] at h
      simp only [eLD, List.map_cons, LinkDefX.erase, definedConsts, List.mem_cons] at hm
      rcases hm with rfl | rfl | hm
      · exact h.1.1
      · exact h.1.2
      · exact noBaseRedefB_sound rest h.2 m hm

/-- Check whether every open axiom in `u` has no hypotheses and matches one of `bool_defs`'s
13 base axioms (`BoolDefs.axioms`), and `Dx` does not clash with base constants when `u` is
non-empty. -/
def baseOpenSemF (Dx : List LinkDefX) (u : List XFAx) : Bool :=
  u.isEmpty || (noBaseRedefB Dx && u.all fun a => a.hs.isEmpty && BoolDefs.axioms.any fun b => tmEqE a.c b)

/-- Unconditional semantic linking soundness when all open axioms are in `BoolDefs.axioms`
(or there are no open axioms at all): every export of every linked article (constant AND type
definitions included) holds in `linkModel (eLD Dx) V` with no remaining axiom assumptions, and
every defined/primitive constant in every export occurs at a type instance of its DAG signature. -/
theorem linkFastSem_bool {arts : List (String × Report)}
    (hchk : ∀ p, p ∈ arts → checkText p.1 = .ok p.2)
    {order : List (List XFThm) → List DefKey}
    {Dx : List LinkDefX} {ls : List (List XFThm)} {u : List XFAx}
    (h : linkFastSem (arts.map Prod.snd) order = .ok (Dx, ls, u))
    (hb : baseOpenSemF Dx u = true) (V : NeVar) :
    LinkDAGWF [] [] (eLD Dx) ∧
    (∀ p, p ∈ arts → ∀ th, th ∈ p.2.exports →
      Sat [(th.hyps.map eraseTm, eraseTm th.concl)] (linkModel (eLD Dx) V) ∧
      Sat [forgetThm th] (linkModel (eLD Dx) V)) ∧
    (∀ p, p ∈ arts → ∀ th, th ∈ p.2.exports →
      InstSigTm (sigOf (eLD Dx)) (forgetAll th.concl) ∧
      ∀ hyp, hyp ∈ th.hyps → InstSigTm (sigOf (eLD Dx)) (forgetAll hyp)) := by
  have hcopy := h
  simp only [linkFastSem] at hcopy
  split at hcopy; · cases hcopy
  rename_i ls' xs hx
  simp only [linkCheckSemX] at hcopy
  cases hdag : dagWFG {} {} (linkDefListX ls' (order ls')) with
  | none => simp only [hdag] at hcopy; cases hcopy
  | some sm =>
    simp only [hdag] at hcopy
    by_cases hinst : (!ls'.all fun l => l.all fun y => instSigTmB sm y.c && y.hs.all (instSigTmB sm)) = true
    · simp only [hinst, ite_true] at hcopy; cases hcopy
    simp only [hinst, Bool.false_eq_true, ite_false] at hcopy
    cases hval : valFastSem (dagMapsOf (linkDefListX ls' (order ls'))) {} ls' with
    | none => simp only [hval] at hcopy; cases hcopy
    | some u' =>
      simp only [hval, Except.ok.injEq, Prod.mk.injEq] at hcopy
      obtain ⟨rfl, rfl, rfl⟩ := hcopy
      have hrs : ∀ r, r ∈ arts.map Prod.snd → ∃ s, StoreOk s ∧ ∀ th, th ∈ r.exports → ThmOk s th := by
        intro r hr
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
        exact checkText_store (hchk p hp)
      obtain ⟨hg, _, hok, hm⟩ := xfReports_ok _ hrs (empty_storeOk {}) hx
      have hDxOk := linkDefListX_ok hok (order ls')
      obtain ⟨hwf, _⟩ := dagWFG_sound _ hDxOk
        (fun _ h' => absurd h' List.not_mem_nil) (fun _ h' => absurd h' List.not_mem_nil) hdag
      simp only [baseOpenSemF, Bool.or_eq_true, Bool.and_eq_true] at hb
      rcases hb with hempty | ⟨hnb, hax⟩
      · have huNil : u' = [] := List.isEmpty_iff.mp hempty
        refine linkFastSem_sound hchk h V ?_
        rw [huNil]; exact sat_of_singles fun _ hq => by cases hq
      · refine linkFastSem_sound hchk h V (sat_of_singles fun q hq => ?_)
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hq
        obtain ⟨l, hl, y, hy, hay⟩ := valFastSem_mem ls' hval a ha
        obtain ⟨s, _, hokl⟩ := hok l hl
        have haok := (hokl y hy).2.2.2.2.2.2.1 a hay
        simp only [List.all_eq_true, Bool.and_eq_true, List.any_eq_true] at hax
        obtain ⟨hnil, b, hbm, hbeq⟩ := hax a ha
        have hhyps : a.ax.hyps = [] :=
          List.eq_nil_of_length_eq_zero (haok.2.2.1.symm.trans (by simp [List.isEmpty_iff.mp hnil]))
        have hconcl : forgetAll a.ax.concl = b := by
          rw [← haok.2.1]
          exact tmBeq_eq _ _ (tmEqE_eq a.c b ▸ hbeq)
        have hq' : forgetAx a.ax = ([], b) := by simp [forgetAx, hhyps, hconcl]
        rw [hq']
        exact sat_mem (boolDefs_sat_linkModel hwf (noBaseRedefB_sound _ hnb) V)
          (List.mem_map_of_mem (f := fun b => (([] : List Term), b)) hbm)

/-- **Consistency and general-model existence of a linked closure (`linkFastSem_bool_consistent`).**
Composes `linkFastSem_bool` with `SelectModel.selectAx_sat_of_eps` and
`SelectModel.exists_derivModel_of_sat`: whenever `linkFastSem` succeeds with only `bool_defs`
axioms open and no base-constant redefinition (`noBaseRedefB Dx = true`), the theory formed by
`SELECT_AX` together with every provenance-erased exported theorem of every linked article is
satisfied by the standard model `linkModel (eLD Dx) V`, is consistent (`Consistent`), and admits a
general Henkin model (`∃ F, DerivModel _ F`). -/
theorem linkFastSem_bool_consistent {arts : List (String × Report)}
    (hchk : ∀ p, p ∈ arts → checkText p.1 = .ok p.2)
    {order : List (List XFThm) → List DefKey}
    {Dx : List LinkDefX} {ls : List (List XFThm)} {u : List XFAx}
    (h : linkFastSem (arts.map Prod.snd) order = .ok (Dx, ls, u))
    (hb : baseOpenSemF Dx u = true) (hnb : noBaseRedefB Dx = true) (V : NeVar) :
    let T := selectAx :: arts.flatMap fun p => p.2.exports.map forgetThm
    Sat T (linkModel (eLD Dx) V) ∧ Consistent T (fun _ => False) ∧ ∃ F, DerivModel T F := by
  intro T
  obtain ⟨hwf, hsatExp, _⟩ := linkFastSem_bool hchk h hb V
  have hStd : StdBase (linkModel (eLD Dx) V) := stdBase_linkModel hwf (noBaseRedefB_sound _ hnb) V
  have hSel : Sat [selectAx] (linkModel (eLD Dx) V) := selectAx_sat_of_eps hStd.sSel
  have hSatT : Sat T (linkModel (eLD Dx) V) := by
    refine sat_of_singles fun q hq => ?_
    simp only [T, List.mem_cons, List.mem_flatMap, List.mem_map] at hq
    rcases hq with rfl | ⟨p, hp, th, hth, rfl⟩
    · exact hSel
    · exact (hsatExp p hp th hth).2
  exact ⟨hSatT, exists_derivModel_of_sat List.mem_cons_self hSatT⟩

/-! ## Residual-axiom partition soundness beyond `bool_defs` (`linkFastSem_residual_sound`) -/

/-- Match an erased/forgotten pattern term `pat` against an erased/forgotten target term `tgt`
by finding a type substitution `σ` such that `tmTySubst (substOf σ) pat = tgt`. -/
def tmTyMatchE : Term → Term → List (String × HolType) → Option (List (String × HolType))
  | .mk 0 (.const n .undef pty), .mk 0 (.const n' .undef tty), acc =>
    if n == n' then tyMatchE pty tty acc else none
  | .mk 0 (.fvar n pty), .mk 0 (.fvar n' tty), acc =>
    if n == n' then tyMatchE pty tty acc else none
  | .mk 0 (.bvar i pty), .mk 0 (.bvar i' tty), acc =>
    if i == i' then tyMatchE pty tty acc else none
  | .mk 0 (.app pf pa pty), .mk 0 (.app tf ta tty), acc =>
    match tyMatchE pty tty acc with
    | some acc1 =>
      match tmTyMatchE pf tf acc1 with
      | some acc2 => tmTyMatchE pa ta acc2
      | none => none
    | none => none
  | .mk 0 (.abs pb px pty), .mk 0 (.abs tb tx tty), acc =>
    match tyMatchE pb tb acc with
    | some acc1 =>
      match tyMatchE pty tty acc1 with
      | some acc2 => tmTyMatchE px tx acc2
      | none => none
    | none => none
  | _, _, _ => none

theorem tmTyMatchE_sound :
    (pat tgt : Term) → (acc σ : List (String × HolType)) →
    tmTyMatchE pat tgt acc = some σ →
    Extends acc σ ∧ ∀ σ', Extends σ σ' → tmTySubst (substOf σ') pat = tgt
  | .mk 0 (.const n .undef pty), .mk 0 (.const n' .undef tty), acc, σ, h => by
    simp only [tmTyMatchE] at h
    split at h
    · rename_i hn
      have hn' := eq_of_beq hn; subst hn'
      obtain ⟨hExt, hSub⟩ := tyMatchE_sound pty tty acc σ h
      exact ⟨hExt, fun σ' h' => by simp only [tmTySubst, hSub σ' h']⟩
    · cases h
  | .mk 0 (.fvar n pty), .mk 0 (.fvar n' tty), acc, σ, h => by
    simp only [tmTyMatchE] at h
    split at h
    · rename_i hn
      have hn' := eq_of_beq hn; subst hn'
      obtain ⟨hExt, hSub⟩ := tyMatchE_sound pty tty acc σ h
      exact ⟨hExt, fun σ' h' => by simp only [tmTySubst, hSub σ' h']⟩
    · cases h
  | .mk 0 (.bvar i pty), .mk 0 (.bvar i' tty), acc, σ, h => by
    simp only [tmTyMatchE] at h
    split at h
    · rename_i hi
      have hi' := eq_of_beq hi; subst hi'
      obtain ⟨hExt, hSub⟩ := tyMatchE_sound pty tty acc σ h
      exact ⟨hExt, fun σ' h' => by simp only [tmTySubst, hSub σ' h']⟩
    · cases h
  | .mk 0 (.app pf pa pty), .mk 0 (.app tf ta tty), acc, σ, h => by
    simp only [tmTyMatchE] at h
    cases h1 : tyMatchE pty tty acc with
    | none => simp only [h1] at h; cases h
    | some acc1 =>
      simp only [h1] at h
      obtain ⟨hExt1, hSub1⟩ := tyMatchE_sound pty tty acc acc1 h1
      cases h2 : tmTyMatchE pf tf acc1 with
      | none => simp only [h2] at h; cases h
      | some acc2 =>
        simp only [h2] at h
        obtain ⟨hExt2, hSub2⟩ := tmTyMatchE_sound pf tf acc1 acc2 h2
        obtain ⟨hExt3, hSub3⟩ := tmTyMatchE_sound pa ta acc2 σ h
        exact ⟨hExt1.trans (hExt2.trans hExt3), fun σ' h' => by
          simp only [tmTySubst, hSub1 σ' (hExt2.trans (hExt3.trans h')),
            hSub2 σ' (hExt3.trans h'), hSub3 σ' h']⟩
  | .mk 0 (.abs pb px pty), .mk 0 (.abs tb tx tty), acc, σ, h => by
    simp only [tmTyMatchE] at h
    cases h1 : tyMatchE pb tb acc with
    | none => simp only [h1] at h; cases h
    | some acc1 =>
      simp only [h1] at h
      obtain ⟨hExt1, hSub1⟩ := tyMatchE_sound pb tb acc acc1 h1
      cases h2 : tyMatchE pty tty acc1 with
      | none => simp only [h2] at h; cases h
      | some acc2 =>
        simp only [h2] at h
        obtain ⟨hExt2, hSub2⟩ := tyMatchE_sound pty tty acc1 acc2 h2
        obtain ⟨hExt3, hSub3⟩ := tmTyMatchE_sound px tx acc2 σ h
        exact ⟨hExt1.trans (hExt2.trans hExt3), fun σ' h' => by
          simp only [tmTySubst, hSub1 σ' (hExt2.trans (hExt3.trans h')),
            hSub2 σ' (hExt3.trans h'), hSub3 σ' h']⟩
  | .mk (_ + 1) _, _, _, _, h | _, .mk (_ + 1) _, _, _, h
  | .mk 0 (.const _ (.def _) _), _, _, _, h | .mk 0 (.const _ (.abs _ _) _), _, _, _, h
  | .mk 0 (.const _ (.rep _ _) _), _, _, _, h | _, .mk 0 (.const _ (.def _) _), _, _, h
  | _, .mk 0 (.const _ (.abs _ _) _), _, _, h | _, .mk 0 (.const _ (.rep _ _) _), _, _, h
  | .mk 0 (.const _ .undef _), .mk 0 (.fvar ..), _, _, h
  | .mk 0 (.const _ .undef _), .mk 0 (.bvar ..), _, _, h
  | .mk 0 (.const _ .undef _), .mk 0 (.app ..), _, _, h
  | .mk 0 (.const _ .undef _), .mk 0 (.abs ..), _, _, h
  | .mk 0 (.fvar ..), .mk 0 (.const _ .undef _), _, _, h
  | .mk 0 (.fvar ..), .mk 0 (.bvar ..), _, _, h
  | .mk 0 (.fvar ..), .mk 0 (.app ..), _, _, h
  | .mk 0 (.fvar ..), .mk 0 (.abs ..), _, _, h
  | .mk 0 (.bvar ..), .mk 0 (.const _ .undef _), _, _, h
  | .mk 0 (.bvar ..), .mk 0 (.fvar ..), _, _, h
  | .mk 0 (.bvar ..), .mk 0 (.app ..), _, _, h
  | .mk 0 (.bvar ..), .mk 0 (.abs ..), _, _, h
  | .mk 0 (.app ..), .mk 0 (.const _ .undef _), _, _, h
  | .mk 0 (.app ..), .mk 0 (.fvar ..), _, _, h
  | .mk 0 (.app ..), .mk 0 (.bvar ..), _, _, h
  | .mk 0 (.app ..), .mk 0 (.abs ..), _, _, h
  | .mk 0 (.abs ..), .mk 0 (.const _ .undef _), _, _, h
  | .mk 0 (.abs ..), .mk 0 (.fvar ..), _, _, h
  | .mk 0 (.abs ..), .mk 0 (.bvar ..), _, _, h
  | .mk 0 (.abs ..), .mk 0 (.app ..), _, _, h => by simp [tmTyMatchE] at h

/-- Match an erased/forgotten pattern term `pat` against an un-erased target term `tgt`
without eagerly walking `tgt` via `eraseTm` (short-circuiting on the first structural mismatch
so `isStdBaseAxF` runs in `O(|pat|)` even on large DAG terms). -/
def tmTyMatchF : Term → Term → List (String × HolType) → Option (List (String × HolType))
  | .mk 0 (.const n .undef pty), .mk _ (.const n' .undef tty), acc =>
    if n == n' then tyMatchE pty (eraseTy tty) acc else none
  | .mk 0 (.fvar n pty), .mk _ (.fvar n' tty), acc =>
    if n == n' then tyMatchE pty (eraseTy tty) acc else none
  | .mk 0 (.bvar i pty), .mk _ (.bvar i' tty), acc =>
    if i == i' then tyMatchE pty (eraseTy tty) acc else none
  | .mk 0 (.app pf pa pty), .mk _ (.app tf ta tty), acc =>
    match tmTyMatchF pf tf acc with
    | some acc1 =>
      match tmTyMatchF pa ta acc1 with
      | some acc2 => tyMatchE pty (eraseTy tty) acc2
      | none => none
    | none => none
  | .mk 0 (.abs pb px pty), .mk _ (.abs tb tx tty), acc =>
    match tyMatchE pb (eraseTy tb) acc with
    | some acc1 =>
      match tmTyMatchF px tx acc1 with
      | some acc2 => tyMatchE pty (eraseTy tty) acc2
      | none => none
    | none => none
  | _, _, _ => none

theorem tmTyMatchF_sound :
    (pat tgt : Term) → (acc σ : List (String × HolType)) →
    tmTyMatchF pat tgt acc = some σ →
    Extends acc σ ∧ ∀ σ', Extends σ σ' → tmTySubst (substOf σ') pat = eraseTm tgt
  | .mk 0 (.const n .undef pty), .mk _ (.const n' .undef tty), acc, σ, h => by
    simp only [tmTyMatchF] at h
    split at h
    · rename_i hn
      have hn' := eq_of_beq hn; subst hn'
      obtain ⟨hExt, hSub⟩ := tyMatchE_sound pty (eraseTy tty) acc σ h
      exact ⟨hExt, fun σ' h' => by simp only [tmTySubst, eraseTm, eraseTKind, eraseCProv, hSub σ' h']⟩
    · cases h
  | .mk 0 (.fvar n pty), .mk _ (.fvar n' tty), acc, σ, h => by
    simp only [tmTyMatchF] at h
    split at h
    · rename_i hn
      have hn' := eq_of_beq hn; subst hn'
      obtain ⟨hExt, hSub⟩ := tyMatchE_sound pty (eraseTy tty) acc σ h
      exact ⟨hExt, fun σ' h' => by simp only [tmTySubst, eraseTm, eraseTKind, hSub σ' h']⟩
    · cases h
  | .mk 0 (.bvar i pty), .mk _ (.bvar i' tty), acc, σ, h => by
    simp only [tmTyMatchF] at h
    split at h
    · rename_i hi
      have hi' := eq_of_beq hi; subst hi'
      obtain ⟨hExt, hSub⟩ := tyMatchE_sound pty (eraseTy tty) acc σ h
      exact ⟨hExt, fun σ' h' => by simp only [tmTySubst, eraseTm, eraseTKind, hSub σ' h']⟩
    · cases h
  | .mk 0 (.app pf pa pty), .mk _ (.app tf ta tty), acc, σ, h => by
    simp only [tmTyMatchF] at h
    cases h1 : tmTyMatchF pf tf acc with
    | none => simp only [h1] at h; cases h
    | some acc1 =>
      simp only [h1] at h
      obtain ⟨hExt1, hSub1⟩ := tmTyMatchF_sound pf tf acc acc1 h1
      cases h2 : tmTyMatchF pa ta acc1 with
      | none => simp only [h2] at h; cases h
      | some acc2 =>
        simp only [h2] at h
        obtain ⟨hExt2, hSub2⟩ := tmTyMatchF_sound pa ta acc1 acc2 h2
        obtain ⟨hExt3, hSub3⟩ := tyMatchE_sound pty (eraseTy tty) acc2 σ h
        exact ⟨hExt1.trans (hExt2.trans hExt3), fun σ' h' => by
          simp only [tmTySubst, eraseTm, eraseTKind, hSub1 σ' (hExt2.trans (hExt3.trans h')),
            hSub2 σ' (hExt3.trans h'), hSub3 σ' h']⟩
  | .mk 0 (.abs pb px pty), .mk _ (.abs tb tx tty), acc, σ, h => by
    simp only [tmTyMatchF] at h
    cases h1 : tyMatchE pb (eraseTy tb) acc with
    | none => simp only [h1] at h; cases h
    | some acc1 =>
      simp only [h1] at h
      obtain ⟨hExt1, hSub1⟩ := tyMatchE_sound pb (eraseTy tb) acc acc1 h1
      cases h2 : tmTyMatchF px tx acc1 with
      | none => simp only [h2] at h; cases h
      | some acc2 =>
        simp only [h2] at h
        obtain ⟨hExt2, hSub2⟩ := tmTyMatchF_sound px tx acc1 acc2 h2
        obtain ⟨hExt3, hSub3⟩ := tyMatchE_sound pty (eraseTy tty) acc2 σ h
        exact ⟨hExt1.trans (hExt2.trans hExt3), fun σ' h' => by
          simp only [tmTySubst, eraseTm, eraseTKind, hSub1 σ' (hExt2.trans (hExt3.trans h')),
            hSub2 σ' (hExt3.trans h'), hSub3 σ' h']⟩
  | .mk (_ + 1) _, _, _, _, h
  | .mk 0 (.const _ (.def _) _), _, _, _, h | .mk 0 (.const _ (.abs _ _) _), _, _, _, h
  | .mk 0 (.const _ (.rep _ _) _), _, _, _, h | _, .mk _ (.const _ (.def _) _), _, _, h
  | _, .mk _ (.const _ (.abs _ _) _), _, _, h | _, .mk _ (.const _ (.rep _ _) _), _, _, h
  | .mk 0 (.const _ .undef _), .mk _ (.fvar ..), _, _, h
  | .mk 0 (.const _ .undef _), .mk _ (.bvar ..), _, _, h
  | .mk 0 (.const _ .undef _), .mk _ (.app ..), _, _, h
  | .mk 0 (.const _ .undef _), .mk _ (.abs ..), _, _, h
  | .mk 0 (.fvar ..), .mk _ (.const _ .undef _), _, _, h
  | .mk 0 (.fvar ..), .mk _ (.bvar ..), _, _, h
  | .mk 0 (.fvar ..), .mk _ (.app ..), _, _, h
  | .mk 0 (.fvar ..), .mk _ (.abs ..), _, _, h
  | .mk 0 (.bvar ..), .mk _ (.const _ .undef _), _, _, h
  | .mk 0 (.bvar ..), .mk _ (.fvar ..), _, _, h
  | .mk 0 (.bvar ..), .mk _ (.app ..), _, _, h
  | .mk 0 (.bvar ..), .mk _ (.abs ..), _, _, h
  | .mk 0 (.app ..), .mk _ (.const _ .undef _), _, _, h
  | .mk 0 (.app ..), .mk _ (.fvar ..), _, _, h
  | .mk 0 (.app ..), .mk _ (.bvar ..), _, _, h
  | .mk 0 (.app ..), .mk _ (.abs ..), _, _, h
  | .mk 0 (.abs ..), .mk _ (.const _ .undef _), _, _, h
  | .mk 0 (.abs ..), .mk _ (.fvar ..), _, _, h
  | .mk 0 (.abs ..), .mk _ (.bvar ..), _, _, h
  | .mk 0 (.abs ..), .mk _ (.app ..), _, _, h => by simp [tmTyMatchF] at h

/-- Decide whether an open axiom `a` is a (possibly type-instantiated, possibly weakened) instance
of one of the 23 `StdBase`-verified axioms (`stdBaseAllAxioms`). -/
def isStdBaseAxF (a : XFAx) : Bool :=
  stdBaseAllAxioms.any fun b => (tmTyMatchF b a.c []).isSome

/-- Filter `u` down to ONLY the genuinely non-`StdBase` residual open axioms (discharging every
`bool_defs` and `stdBaseExtraAxioms` instance whenever `noBaseRedefB Dx = true`). -/
def residualOpenF (Dx : List LinkDefX) (u : List XFAx) : List XFAx :=
  if noBaseRedefB Dx then u.filter fun a => !(isStdBaseAxF a) else u

/-- **Residual-axiom semantic linking & `SeqTrue` soundness beyond `bool_defs`**
(`linkFastSem_residual_sound`): for ANY multi-article closure (including all 99 Pancake articles
and 8 Candle articles where open axioms remain beyond `bool_defs`), `linkFastSem` discharges every
constant definition, every `defineTypeOp` type definition, every resolved (including polymorphic
multi-hypothesis!) cross-article import, and every `StdBase` axiom instance automatically.
Assuming ONLY `Sat` of the explicit `residualOpenF Dx u` list, EVERY exported theorem of EVERY
article holds in `linkModel (eLD Dx) V` as `Sat` AND explicitly as `SeqTrue` (preserving every
export's own `th.hyps` with zero silent hypotheses), and satisfies `InstSigTm (sigOf (eLD Dx))`
so no defined or base constant ever hits a non-instance fallback. -/
theorem linkFastSem_residual_sound {arts : List (String × Report)}
    (hchk : ∀ p, p ∈ arts → checkText p.1 = .ok p.2)
    {order : List (List XFThm) → List DefKey}
    {Dx : List LinkDefX} {ls : List (List XFThm)} {u : List XFAx}
    (h : linkFastSem (arts.map Prod.snd) order = .ok (Dx, ls, u)) (V : NeVar)
    (hRes : Sat ((residualOpenF Dx u).map fun a => forgetAx a.ax) (linkModel (eLD Dx) V)) :
    LinkDAGWF [] [] (eLD Dx) ∧
    (∀ p, p ∈ arts → ∀ th, th ∈ p.2.exports →
      Sat [(th.hyps.map eraseTm, eraseTm th.concl)] (linkModel (eLD Dx) V) ∧
      Sat [forgetThm th] (linkModel (eLD Dx) V) ∧
      (∀ σ φ,
        SeqTrue (((linkModel (eLD Dx) V).reindex σ).setFvar φ) (th.hyps.map eraseTm) (eraseTm th.concl) ∧
        SeqTrue (((linkModel (eLD Dx) V).reindex σ).setFvar φ) (th.hyps.map forgetAll) (forgetAll th.concl))) ∧
    (∀ p, p ∈ arts → ∀ th, th ∈ p.2.exports →
      InstSigTm (sigOf (eLD Dx)) (forgetAll th.concl) ∧
      ∀ hyp, hyp ∈ th.hyps → InstSigTm (sigOf (eLD Dx)) (forgetAll hyp)) := by
  have hcopy := h
  simp only [linkFastSem] at hcopy
  split at hcopy; · cases hcopy
  rename_i ls' xs hx
  simp only [linkCheckSemX] at hcopy
  cases hdag : dagWFG {} {} (linkDefListX ls' (order ls')) with
  | none => simp only [hdag] at hcopy; cases hcopy
  | some sm =>
    simp only [hdag] at hcopy
    by_cases hinst : (!ls'.all fun l => l.all fun y => instSigTmB sm y.c && y.hs.all (instSigTmB sm)) = true
    · simp only [hinst, ite_true] at hcopy; cases hcopy
    simp only [hinst, Bool.false_eq_true, ite_false] at hcopy
    cases hval : valFastSem (dagMapsOf (linkDefListX ls' (order ls'))) {} ls' with
    | none => simp only [hval] at hcopy; cases hcopy
    | some u' =>
      simp only [hval, Except.ok.injEq, Prod.mk.injEq] at hcopy
      obtain ⟨rfl, rfl, rfl⟩ := hcopy
      have hrs : ∀ r, r ∈ arts.map Prod.snd → ∃ s, StoreOk s ∧ ∀ th, th ∈ r.exports → ThmOk s th := by
        intro r hr
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
        exact checkText_store (hchk p hp)
      obtain ⟨hg, _, hok, hm⟩ := xfReports_ok _ hrs (empty_storeOk {}) hx
      have hDxOk := linkDefListX_ok hok (order ls')
      obtain ⟨hwf, _⟩ := dagWFG_sound _ hDxOk
        (fun _ h' => absurd h' List.not_mem_nil) (fun _ h' => absurd h' List.not_mem_nil) hdag
      have hOpen : Sat (u'.map fun a => forgetAx a.ax) (linkModel (eLD (linkDefListX ls' (order ls'))) V) := by
        by_cases hnb : noBaseRedefB (linkDefListX ls' (order ls')) = true
        · refine sat_of_singles fun q hq => ?_
          obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hq
          by_cases hstd : isStdBaseAxF a = true
          · obtain ⟨l, hl, y, hy, hay⟩ := valFastSem_mem ls' hval a ha
            obtain ⟨s, _, hokl⟩ := hok l hl
            have haok := (hokl y hy).2.2.2.2.2.2.1 a hay
            simp only [isStdBaseAxF, List.any_eq_true, Option.isSome_iff_exists] at hstd
            obtain ⟨b, hbm, σ, hσ⟩ := hstd
            have hsub := (tmTyMatchF_sound b a.c [] σ hσ).2 σ (Extends.refl σ)
            have hSatB := sat_mem (stdBaseAllAxioms_sat_linkModel hwf (noBaseRedefB_sound _ hnb) V)
              (List.mem_map_of_mem (f := fun x => (([] : List Term), x)) hbm)
            have hStdM := stdBase_linkModel hwf (noBaseRedefB_sound _ hnb) V
            obtain ⟨wb, _⟩ := stdBaseAll_holds hStdM b hbm
            have hcov : CoversF ([], b) (forgetAx a.ax) :=
              ⟨substOf σ, by show tmTySubst (substOf σ) b = forgetAll a.ax.concl; rw [← haok.2.1]; exact hsub,
                fun _ h => absurd h List.not_mem_nil⟩
            refine sat_coversF hSatB hcov ⟨wb⟩ (fun _ h => absurd h List.not_mem_nil) (fun x hx => ?_)
            simp only [forgetAx, List.mem_map] at hx
            obtain ⟨z, hz, rfl⟩ := hx
            obtain ⟨wz⟩ := haok.2.2.2.2.2.2 (eraseTm z) (List.mem_map_of_mem hz)
            exact ⟨by rw [← forgetAll_eraseTm]; exact forgetAllWt wz⟩
          · have hmem : a ∈ residualOpenF (linkDefListX ls' (order ls')) u' := by
              simp only [residualOpenF, hnb, ite_true, List.mem_filter]
              exact ⟨ha, by simpa using hstd⟩
            exact sat_mem hRes (List.mem_map_of_mem hmem)
        · simp only [residualOpenF, hnb, Bool.false_eq_true, ite_false] at hRes
          exact hRes
      obtain ⟨hwf', hsat, hinstExp⟩ := linkFastSem_sound hchk h V hOpen
      refine ⟨hwf', fun p hp th hth => ?_, hinstExp⟩
      obtain ⟨hE, hF⟩ := hsat p hp th hth
      exact ⟨hE, hF, fun σ φ => ⟨hE.2 σ φ _ List.mem_cons_self, hF.2 σ φ _ List.mem_cons_self⟩⟩

end PanZk.HolMeta

/-- info: 'PanZk.HolMeta.linkFastSem_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PanZk.HolMeta.linkFastSem_sound

/-- info: 'PanZk.HolMeta.linkFastSem_bool' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PanZk.HolMeta.linkFastSem_bool

/-- info: 'PanZk.HolMeta.linkFastSem_residual_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PanZk.HolMeta.linkFastSem_residual_sound

/-- info: 'PanZk.HolMeta.linkFastSem_bool_consistent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PanZk.HolMeta.linkFastSem_bool_consistent
