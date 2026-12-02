import PanZk.HolMeta.BoolDefsTrue
import PanZk.HolMeta.TypeDefInh
import PanZk.Tactics.HolMetaTac

/-!
Semantic cross-article linking with type definitions and full provenance erasure.

In multi-article HOL4 closures (such as the 99 Pancake articles and `prove_base_assums`),
a type operator `T` defined via `defineTypeOp` in one article carries provenance `.def pred vs`
there, while every later article imports `T` as `.undef`, along with its `abs` and `rep`
constants as `.undef`. Syntactic relabeling cannot rewrite types without risking variable
capture in `absThm`.

Here we instead build a single provenance-blind model `linkModel D V` by recursion along a
topologically ordered DAG `D : List LinkDef` containing both constant definitions (`cdef`)
and type definitions (`tdef`). With `opLift`, even `bool` and `->` are interpreted
uniformly regardless of provenance, so `semTy V (opLift o) (forgetTy T) = semTy V (opLift o) T`
holds unconditionally for every type `T`. Consequently, every checked article is verified
directly in `linkModel D V` via `checkText_sat` without relabeling any derivation, and type
definitions are discharged from `DefOk` and `ThmOk.cover`.
-/

namespace PanZk.HolMeta

open PanZk.OpenTheory
open Classical

/-! ## Complete provenance erasure (`forgetTy` and `forgetAll`) -/

mutual
/-- Erase node ids and every type-operator provenance. -/
def forgetTy : HolType → HolType
  | .mk _ (.var n) => .mk 0 (.var n)
  | .mk _ (.op n _ args) => .mk 0 (.op n .undef (forgetTyList args))

def forgetTyList : List HolType → List HolType
  | [] => []
  | t :: ts => forgetTy t :: forgetTyList ts
end

/-- Erase node ids, every constant provenance, and every type-operator provenance. -/
def forgetAll : Term → Term
  | .mk _ (.const n _ ty) => .mk 0 (.const n .undef (forgetTy ty))
  | .mk _ (.fvar n ty) => .mk 0 (.fvar n (forgetTy ty))
  | .mk _ (.bvar i ty) => .mk 0 (.bvar i (forgetTy ty))
  | .mk _ (.app f a ty) => .mk 0 (.app (forgetAll f) (forgetAll a) (forgetTy ty))
  | .mk _ (.abs b x ty) => .mk 0 (.abs (forgetTy b) (forgetAll x) (forgetTy ty))

mutual
theorem forgetTy_idem : (t : HolType) → forgetTy (forgetTy t) = forgetTy t
  | .mk _ (.var _) => rfl
  | .mk _ (.op _ _ args) => by simp only [forgetTy, forgetTyList_idem args]

theorem forgetTyList_idem : (ts : List HolType) → forgetTyList (forgetTyList ts) = forgetTyList ts
  | [] => rfl
  | t :: ts => by simp only [forgetTyList, forgetTy_idem t, forgetTyList_idem ts]
end

theorem forgetAll_idem : (t : Term) → forgetAll (forgetAll t) = forgetAll t
  | .mk _ (.const _ _ ty) => by simp only [forgetAll, forgetTy_idem ty]
  | .mk _ (.fvar _ ty) => by simp only [forgetAll, forgetTy_idem ty]
  | .mk _ (.bvar _ ty) => by simp only [forgetAll, forgetTy_idem ty]
  | .mk _ (.app f a ty) => by simp only [forgetAll, forgetAll_idem f, forgetAll_idem a, forgetTy_idem ty]
  | .mk _ (.abs b x ty) => by simp only [forgetAll, forgetTy_idem b, forgetAll_idem x, forgetTy_idem ty]

mutual
theorem forgetTy_eraseTy : (t : HolType) → forgetTy (eraseTy t) = forgetTy t
  | .mk _ (.var _) => rfl
  | .mk _ (.op _ _ args) => by simp only [eraseTy, eraseTyKind, forgetTy, forgetTyList_eraseTyList args]

theorem forgetTyList_eraseTyList : (ts : List HolType) → forgetTyList (eraseTyList ts) = forgetTyList ts
  | [] => rfl
  | t :: ts => by simp only [eraseTyList, forgetTyList, forgetTy_eraseTy t, forgetTyList_eraseTyList ts]
end

theorem forgetAll_eraseTm : (t : Term) → forgetAll (eraseTm t) = forgetAll t
  | .mk _ (.const _ _ ty) => by simp only [eraseTm, eraseTKind, forgetAll, forgetTy_eraseTy ty]
  | .mk _ (.fvar _ ty) => by simp only [eraseTm, eraseTKind, forgetAll, forgetTy_eraseTy ty]
  | .mk _ (.bvar _ ty) => by simp only [eraseTm, eraseTKind, forgetAll, forgetTy_eraseTy ty]
  | .mk _ (.app f a ty) => by
    simp only [eraseTm, eraseTKind, forgetAll, forgetAll_eraseTm f, forgetAll_eraseTm a, forgetTy_eraseTy ty]
  | .mk _ (.abs b x ty) => by
    simp only [eraseTm, eraseTKind, forgetAll, forgetTy_eraseTy b, forgetAll_eraseTm x, forgetTy_eraseTy ty]

theorem forgetTy_bool (i : Nat) : forgetTy (boolAt i) = boolAt 0 := rfl

theorem forgetTy_arrow (i : Nat) (a b : HolType) :
    forgetTy (arrowAt i a b) = arrowAt 0 (forgetTy a) (forgetTy b) := rfl

theorem forgetAll_typeOf : (t : Term) → (forgetAll t).typeOf = forgetTy t.typeOf
  | .mk _ (.const _ _ _) => rfl
  | .mk _ (.fvar _ _) => rfl
  | .mk _ (.bvar _ _) => rfl
  | .mk _ (.app _ _ _) => rfl
  | .mk _ (.abs _ _ _) => rfl

theorem forgetTy_firstArg (t : HolType) : forgetTy (firstArg t) = firstArg (forgetTy t) := by
  cases t with
  | mk _ k =>
    cases k with
    | var _ => rfl
    | op _ _ args => cases args <;> rfl

theorem forgetTyList_eq_map : (ts : List HolType) → forgetTyList ts = ts.map forgetTy
  | [] => rfl
  | t :: ts => by simp only [forgetTyList, List.map_cons, forgetTyList_eq_map ts]

theorem forgetTyList_tvars : (vs : List String) → forgetTyList (tvars vs) = tvars vs
  | [] => rfl
  | v :: vs => by
    have ih := forgetTyList_tvars vs
    simp only [tvars, List.map_cons, forgetTyList, forgetTy] at ih ⊢
    rw [ih]

mutual
theorem forgetTy_tySubst (σ : String → HolType) :
    (t : HolType) → forgetTy (tySubst σ t) = tySubst (fun v => forgetTy (σ v)) (forgetTy t)
  | .mk _ (.var _) => rfl
  | .mk _ (.op _ _ args) => by simp only [tySubst, forgetTy, forgetTyList_tySubst σ args]

theorem forgetTyList_tySubst (σ : String → HolType) :
    (ts : List HolType) →
      forgetTyList (tySubstList σ ts) = tySubstList (fun v => forgetTy (σ v)) (forgetTyList ts)
  | [] => rfl
  | t :: ts => by simp only [tySubstList, forgetTyList, forgetTy_tySubst σ t, forgetTyList_tySubst σ ts]
end

theorem forgetAll_tmTySubst (σ : String → HolType) :
    (t : Term) → forgetAll (tmTySubst σ t) = tmTySubst (fun v => forgetTy (σ v)) (forgetAll t)
  | .mk _ (.const _ _ ty) => by simp only [tmTySubst, forgetAll, forgetTy_tySubst σ ty]
  | .mk _ (.fvar _ ty) => by simp only [tmTySubst, forgetAll, forgetTy_tySubst σ ty]
  | .mk _ (.bvar _ ty) => by simp only [tmTySubst, forgetAll, forgetTy_tySubst σ ty]
  | .mk _ (.app f a ty) => by
    simp only [tmTySubst, forgetAll, forgetAll_tmTySubst σ f, forgetAll_tmTySubst σ a, forgetTy_tySubst σ ty]
  | .mk _ (.abs b x ty) => by
    simp only [tmTySubst, forgetAll, forgetTy_tySubst σ b, forgetAll_tmTySubst σ x, forgetTy_tySubst σ ty]

mutual
theorem eraseTy_of_forgetTy : (t : HolType) → eraseTy (forgetTy t) = forgetTy t
  | .mk _ (.var _) => rfl
  | .mk _ (.op _ _ args) => by simp only [forgetTy, eraseTy, eraseTyKind, eraseTyProv, eraseTyList_of_forgetTyList args]

theorem eraseTyList_of_forgetTyList : (ts : List HolType) → eraseTyList (forgetTyList ts) = forgetTyList ts
  | [] => rfl
  | t :: ts => by simp only [forgetTyList, eraseTyList, eraseTy_of_forgetTy t, eraseTyList_of_forgetTyList ts]
end

theorem eraseTm_of_forgetAll : (t : Term) → eraseTm (forgetAll t) = forgetAll t
  | .mk _ (.const _ _ ty) => by simp only [forgetAll, eraseTm, eraseTKind, eraseCProv, eraseTy_of_forgetTy ty]
  | .mk _ (.fvar _ ty) => by simp only [forgetAll, eraseTm, eraseTKind, eraseTy_of_forgetTy ty]
  | .mk _ (.bvar _ ty) => by simp only [forgetAll, eraseTm, eraseTKind, eraseTy_of_forgetTy ty]
  | .mk _ (.app f a ty) => by
    simp only [forgetAll, eraseTm, eraseTKind, eraseTm_of_forgetAll f, eraseTm_of_forgetAll a, eraseTy_of_forgetTy ty]
  | .mk _ (.abs b x ty) => by
    simp only [forgetAll, eraseTm, eraseTKind, eraseTy_of_forgetTy b, eraseTm_of_forgetAll x, eraseTy_of_forgetTy ty]

/-- Typing is preserved by `forgetAll`. -/
def forgetAllWt : {Γ : List HolType} → {t : Term} → {ty : HolType} → Wt Γ t ty →
    Wt (Γ.map forgetTy) (forgetAll t) (forgetTy ty)
  | Γ, _, _, .bvar _ i ty _ h =>
    .bvar (Γ.map forgetTy) i (forgetTy ty) 0 (by simp [List.getElem?_map, h])
  | Γ, _, _, .fvar _ n ty _ => .fvar (Γ.map forgetTy) n (forgetTy ty) 0
  | Γ, _, _, .const _ n _ ty _ => .const (Γ.map forgetTy) n .undef (forgetTy ty) 0
  | Γ, _, _, .app _ _ _ dom cod _ _ wf wa =>
    .app (Γ.map forgetTy) _ _ (forgetTy dom) (forgetTy cod) 0 0 (forgetAllWt wf) (forgetAllWt wa)
  | Γ, _, _, .abs _ _ bty cod _ _ wb =>
    .abs (Γ.map forgetTy) _ (forgetTy bty) (forgetTy cod) 0 0 (forgetAllWt wb)

mutual
theorem tyVarsAll_forgetTy {P : String → Prop} :
    (t : HolType) → tyVarsAll P (forgetTy t) ↔ tyVarsAll P t
  | .mk _ (.var _) => Iff.rfl
  | .mk _ (.op _ _ args) => tyVarsAllList_forgetTyList args

theorem tyVarsAllList_forgetTyList {P : String → Prop} :
    (ts : List HolType) → tyVarsAllList P (forgetTyList ts) ↔ tyVarsAllList P ts
  | [] => Iff.rfl
  | t :: ts => and_congr (tyVarsAll_forgetTy t) (tyVarsAllList_forgetTyList ts)
end

theorem closedTm_forgetAll : (t : Term) → closedTm (forgetAll t) ↔ closedTm t
  | .mk _ (.const _ _ _) => Iff.rfl
  | .mk _ (.fvar _ _) => Iff.rfl
  | .mk _ (.bvar _ _) => Iff.rfl
  | .mk _ (.app f a _) => and_congr (closedTm_forgetAll f) (closedTm_forgetAll a)
  | .mk _ (.abs _ x _) => and_congr Iff.rfl (closedTm_forgetAll x)

theorem tyIn_forgetAll {P : String → Prop} : (t : Term) → TyIn P (forgetAll t) ↔ TyIn P t
  | .mk _ (.const _ _ ty) => tyVarsAll_forgetTy ty
  | .mk _ (.fvar _ ty) => tyVarsAll_forgetTy ty
  | .mk _ (.bvar _ _) => Iff.rfl
  | .mk _ (.app f a _) => and_congr (tyIn_forgetAll f) (tyIn_forgetAll a)
  | .mk _ (.abs b x _) => and_congr (tyVarsAll_forgetTy b) (tyIn_forgetAll x)

theorem cdefE_forgetAll {rhs : Term} (h : CdefWF rhs) : CdefE (forgetAll rhs) := by
  obtain ⟨hcl, ⟨w⟩, hcov⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rw [← forgetAll_eraseTm rhs]
    exact (closedTm_forgetAll _).mpr hcl
  · rw [forgetAll_typeOf, ← forgetAll_eraseTm rhs, ← forgetTy_eraseTy rhs.typeOf]
    exact ⟨forgetAllWt w⟩
  · intro P hP
    rw [forgetAll_typeOf, ← forgetTy_eraseTy rhs.typeOf, tyVarsAll_forgetTy] at hP
    rw [← forgetAll_eraseTm rhs, tyIn_forgetAll]
    exact hcov P hP

/-- What `defineTypeOp` checks, on a forgotten predicate. -/
def TdefE (pred : Term) (vs : List String) : Prop :=
  closedTm pred ∧
  Nonempty (Wt [] pred (arrowAt 0 (firstArg pred.typeOf) (boolAt 0))) ∧
  TyIn (fun v => v ∈ vs) pred ∧
  tyVarsAll (fun v => v ∈ vs) (firstArg pred.typeOf)

theorem tdefE_forgetAll {pred : Term} {vs : List String} (h : TdefWF pred vs) :
    TdefE (forgetAll pred) vs := by
  obtain ⟨hcl, ⟨w⟩, hv, hvr⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← forgetAll_eraseTm pred]
    exact (closedTm_forgetAll _).mpr hcl
  · have w' : Wt [] (forgetAll (eraseTm pred))
        (arrowAt 0 (forgetTy (firstArg (eraseTm pred).typeOf)) (boolAt 0)) := forgetAllWt w
    rw [forgetAll_eraseTm, forgetTy_firstArg, ← forgetAll_typeOf, forgetAll_eraseTm] at w'
    exact ⟨w'⟩
  · rw [← forgetAll_eraseTm pred, tyIn_forgetAll]
    exact hv
  · rw [← forgetAll_eraseTm pred, forgetAll_typeOf, ← forgetTy_firstArg, tyVarsAll_forgetTy]
    exact hvr

/-! ## Unconditionally provenance-blind operator lifting -/

/-- A provenance-blind operator interpretation lifted from a name-only one, mapping `bool`
(0 args) to `Prop` and `->` (2 args) to Lean functions regardless of provenance. -/
def opLift (o : OTName → List Type → Type) : OpInterp :=
  fun n _ As =>
    match n.comps, As with
    | ["bool"], [] => Prop
    | ["->"], [A, B] => A → B
    | _, _ => o n As

theorem opLift_ne {o : OTName → List Type → Type} (ho : ∀ n As, Nonempty (o n As)) :
    ∀ n p As, (∀ A, A ∈ As → Nonempty A) → Nonempty (opLift o n p As) := by
  intro n _ As hA
  unfold opLift
  cases hc : n.comps with
  | nil => exact ho n As
  | cons s ss =>
    cases ss with
    | nil =>
      by_cases hb : s = "bool"
      · subst hb
        cases As with
        | nil => exact ⟨True⟩
        | cons _ _ => exact ho n _
      · by_cases ha : s = "->"
        · subst ha
          cases As with
          | nil => exact ho n []
          | cons A rest =>
            cases rest with
            | nil => exact ho n [A]
            | cons B rest2 =>
              cases rest2 with
              | nil =>
                obtain ⟨b⟩ := hA B (by simp)
                exact ⟨fun _ => b⟩
              | cons _ _ => exact ho n _
        · simp [hb, ha]
          exact ho n As
    | cons _ _ =>
      simp only
      exact ho n As

theorem opLift_nonprim (o : OTName → List Type → Type) {n : OTName} (hb : n ≠ boolName)
    (ha : n ≠ arrowName) (p : TyProv) (As : List Type) :
    opLift o n p As = o n As := by
  unfold opLift
  split
  · rename_i he
    exact absurd (by cases n; simp only [boolName] at *; exact congrArg OTName.mk he) hb
  · rename_i he
    exact absurd (by cases n; simp only [arrowName] at *; exact congrArg OTName.mk he) ha
  · rfl

mutual
/-- Under `opLift o`, `forgetTy` preserves carriers unconditionally for every `HolType`. -/
theorem semTy_forgetTy (V : VarInterp) (o : OTName → List Type → Type) :
    (T : HolType) → semTy V (opLift o) (forgetTy T) = semTy V (opLift o) T
  | .mk _ (.var _) => rfl
  | .mk _ (.op n p args) => by
    have hl := semTyList_forgetTyList V o args
    match p, args, hl with
    | .undef, [], _ => rfl
    | .undef, [a], hl =>
      simp only [semTyList, forgetTyList, List.cons.injEq] at hl
      simp only [forgetTy, forgetTyList, semTy, hl.1]
    | .undef, [a, b], hl =>
      simp only [semTyList, forgetTyList, List.cons.injEq] at hl
      simp only [forgetTy, forgetTyList, semTy, hl.1, hl.2.1]
    | .undef, a :: b :: c :: rest, hl =>
      simp only [semTyList, forgetTyList, List.cons.injEq] at hl
      simp only [forgetTy, forgetTyList, semTy, hl.1, hl.2.1, hl.2.2.1, hl.2.2.2]
    | .def q ws, [], _ =>
      simp only [forgetTy, forgetTyList, semTy, semTyList, opLift]
      cases h : n.comps with
      | nil => simp
      | cons s ss =>
        cases ss with
        | nil =>
          by_cases hs : s = "bool"
          · subst hs; simp
          · simp [hs]
        | cons _ _ => simp
    | .def q ws, [a], hl =>
      simp only [semTyList, forgetTyList, List.cons.injEq] at hl
      simp only [forgetTy, forgetTyList, semTy, semTyList, opLift, hl.1]
    | .def q ws, [a, b], hl =>
      simp only [semTyList, forgetTyList, List.cons.injEq] at hl
      simp only [forgetTy, forgetTyList, semTy, semTyList, opLift, hl.1, hl.2.1]
      cases h : n.comps with
      | nil => simp
      | cons s ss =>
        cases ss with
        | nil =>
          by_cases hs : s = "->"
          · subst hs; simp
          · simp [hs]
        | cons _ _ => simp
    | .def q ws, a :: b :: c :: rest, hl =>
      simp only [semTyList, forgetTyList, List.cons.injEq] at hl
      simp only [forgetTy, forgetTyList, semTy, semTyList, opLift, hl.1, hl.2.1, hl.2.2.1, hl.2.2.2]

theorem semTyList_forgetTyList (V : VarInterp) (o : OTName → List Type → Type) :
    (ts : List HolType) →
      semTyList V (opLift o) (forgetTyList ts) = semTyList V (opLift o) ts
  | [] => rfl
  | t :: ts => by
    simp only [forgetTyList, semTyList, semTy_forgetTy V o t, semTyList_forgetTyList V o ts]
end

/-! ## Operator and constant avoidance predicates -/

mutual
/-- No operator name in `T` satisfies `bad`. -/
def TyNoOp (bad : OTName → Prop) : HolType → Prop
  | .mk _ (.var _) => True
  | .mk _ (.op n _ args) => ¬ bad n ∧ TyNoOpList bad args

def TyNoOpList (bad : OTName → Prop) : List HolType → Prop
  | [] => True
  | t :: ts => TyNoOp bad t ∧ TyNoOpList bad ts
end

mutual
theorem tyNoOp_mono {P Q : OTName → Prop} (h : ∀ n, Q n → P n) :
    (T : HolType) → TyNoOp P T → TyNoOp Q T
  | .mk _ (.var _), _ => trivial
  | .mk _ (.op n _ args), ⟨hn, ha⟩ => ⟨fun hq => hn (h n hq), tyNoOpList_mono h args ha⟩

theorem tyNoOpList_mono {P Q : OTName → Prop} (h : ∀ n, Q n → P n) :
    (ts : List HolType) → TyNoOpList P ts → TyNoOpList Q ts
  | [], _ => trivial
  | t :: ts, ht => ⟨tyNoOp_mono h t ht.1, tyNoOpList_mono h ts ht.2⟩
end

theorem tyNoOp_firstArg {bad : OTName → Prop} (T : HolType) (h : TyNoOp bad T) :
    TyNoOp bad (firstArg T) := by
  cases T with
  | mk _ k =>
    cases k with
    | var _ => trivial
    | op _ _ args =>
      cases args with
      | nil => exact h
      | cons a _ => exact h.2.1

theorem opLift_congr {o₁ o₂ : OTName → List Type → Type} {bad : OTName → Prop}
    (ho : ∀ n As, ¬ bad n → o₁ n As = o₂ n As) {n : OTName} (hn : ¬ bad n)
    (p : TyProv) (As : List Type) : opLift o₁ n p As = opLift o₂ n p As := by
  unfold opLift
  cases h : n.comps with
  | nil => exact ho n As hn
  | cons s ss =>
    cases ss with
    | nil =>
      by_cases hb : s = "bool"
      · subst hb
        cases As with
        | nil => rfl
        | cons _ _ => exact ho n _ hn
      · by_cases ha : s = "->"
        · subst ha
          cases As with
          | nil => exact ho n [] hn
          | cons A rest =>
            cases rest with
            | nil => exact ho n [A] hn
            | cons B rest2 =>
              cases rest2 with
              | nil => rfl
              | cons _ _ => exact ho n _ hn
        · simp [hb, ha]; exact ho n As hn
    | cons _ _ => simp only; exact ho n As hn

mutual
theorem semTy_congrOp (V : VarInterp) (o₁ o₂ : OTName → List Type → Type) {bad : OTName → Prop}
    (ho : ∀ n As, ¬ bad n → o₁ n As = o₂ n As) :
    (T : HolType) → TyNoOp bad T → semTy V (opLift o₁) T = semTy V (opLift o₂) T
  | .mk _ (.var _), _ => rfl
  | .mk _ (.op n p args), ⟨hn, ha⟩ => by
    have hl := semTyList_congrOp V o₁ o₂ ho args ha
    match p, args, hl with
    | .undef, [], _ =>
      simp only [semTy]
      split
      · rfl
      · exact opLift_congr ho hn .undef []
    | .undef, [a], hl =>
      simp only [semTyList, List.cons.injEq] at hl
      simp only [semTy, hl.1, opLift_congr ho hn .undef _]
    | .undef, [a, b], hl =>
      simp only [semTyList, List.cons.injEq] at hl
      simp only [semTy, hl.1, hl.2.1]
      split
      · rfl
      · exact opLift_congr ho hn .undef _
    | .undef, a :: b :: c :: rest, hl =>
      simp only [semTyList, List.cons.injEq] at hl
      simp only [semTy, hl.1, hl.2.1, hl.2.2.1, hl.2.2.2, opLift_congr ho hn .undef _]
    | .def q ws, args, hl =>
      simp only [semTy, hl, opLift_congr ho hn (.def q ws) _]

theorem semTyList_congrOp (V : VarInterp) (o₁ o₂ : OTName → List Type → Type) {bad : OTName → Prop}
    (ho : ∀ n As, ¬ bad n → o₁ n As = o₂ n As) :
    (ts : List HolType) → TyNoOpList bad ts → semTyList V (opLift o₁) ts = semTyList V (opLift o₂) ts
  | [], _ => rfl
  | t :: ts, h => by
    simp only [semTyList, semTy_congrOp V o₁ o₂ ho t h.1, semTyList_congrOp V o₁ o₂ ho ts h.2]
end

/-- No constant in `t` satisfies `bad`. -/
def TmNoConst (bad : OTName → Prop) (t : Term) : Prop :=
  leafAll (fun n _ _ => ¬ bad n) (fun _ _ => True) (fun _ => True) t

/-- No type operator in `t` satisfies `bad`. -/
def TmNoOp (bad : OTName → Prop) (t : Term) : Prop :=
  leafAll (fun _ _ ty => TyNoOp bad ty) (fun _ ty => TyNoOp bad ty) (TyNoOp bad) t

theorem tmNoConst_mono {P Q : OTName → Prop} (h : ∀ n, Q n → P n) (t : Term) (ht : TmNoConst P t) :
    TmNoConst Q t :=
  leafAll_mono (fun n _ _ hp hq => hp (h n hq)) (fun _ _ _ => trivial) (fun _ _ => trivial) t ht

theorem tmNoOp_mono {P Q : OTName → Prop} (h : ∀ n, Q n → P n) (t : Term) (ht : TmNoOp P t) :
    TmNoOp Q t :=
  leafAll_mono (fun _ _ ty => tyNoOp_mono h ty) (fun _ ty => tyNoOp_mono h ty) (fun ty => tyNoOp_mono h ty) t ht

theorem tmNoConst_tmTySubst {bad : OTName → Prop} (σ : String → HolType) :
    (t : Term) → TmNoConst bad t → TmNoConst bad (tmTySubst σ t)
  | .mk _ (.const _ _ _), h => h
  | .mk _ (.fvar _ _), _ => trivial
  | .mk _ (.bvar _ _), _ => trivial
  | .mk _ (.app f a _), h => ⟨tmNoConst_tmTySubst σ f h.1, tmNoConst_tmTySubst σ a h.2⟩
  | .mk _ (.abs _ x _), h => ⟨trivial, tmNoConst_tmTySubst σ x h.2⟩

/-! ## Unified definition DAG (`LinkDef`) -/

/-- A single definition in the cross-article DAG, with its right-hand side or predicate
completely provenance-erased (`forgetAll`). -/
inductive LinkDef where
  | cdef (name : OTName) (rhs : Term)
  | tdef (tname absN repN : OTName) (vs : List String) (pred : Term)

/-- The generic type of a constant in a definition DAG (extending `primPat`). -/
def sigOf : List LinkDef → OTName → Option HolType
  | [], n => primPat n
  | .cdef c rhs :: rest, n => if n = c then some rhs.typeOf else sigOf rest n
  | .tdef tn a r vs pred :: rest, n =>
    if n = a then some (arrowAt 0 (firstArg pred.typeOf) (.mk 0 (.op tn .undef (tvars vs))))
    else if n = r then some (arrowAt 0 (.mk 0 (.op tn .undef (tvars vs))) (firstArg pred.typeOf))
    else sigOf rest n

/-- A constant occurs at an instance of its DAG generic type (after `forgetTy`). -/
def InstSig (S : OTName → Option HolType) (n : OTName) (T : HolType) : Prop :=
  match S n with
  | some pat => ∃ σ, tySubst σ pat = forgetTy T
  | none => True

/-- Every leaf constant of `t` occurs at an instance of its DAG generic type. -/
def InstSigTm (S : OTName → Option HolType) (t : Term) : Prop :=
  leafAll (fun n _ ty => InstSig S n ty) (fun _ _ => True) (fun _ => True) t

theorem instSig_inst {S : OTName → Option HolType} {n : OTName} {T : HolType}
    (h : InstSig S n T) (τ : String → HolType) : InstSig S n (tySubst τ T) := by
  unfold InstSig at h ⊢
  cases hS : S n with
  | none => trivial
  | some pat =>
    rw [hS] at h
    obtain ⟨σ, hσ⟩ := h
    refine ⟨tyComp σ (fun v => forgetTy (τ v)), ?_⟩
    rw [← tySubst_comp, hσ, forgetTy_tySubst]

theorem instSig_forgetTy {S : OTName → Option HolType} {n : OTName} {T : HolType} :
    InstSig S n (forgetTy T) ↔ InstSig S n T := by
  unfold InstSig
  rw [forgetTy_idem]

theorem instSigTm_forgetAll {S : OTName → Option HolType} :
    (t : Term) → InstSigTm S (forgetAll t) ↔ InstSigTm S t
  | .mk _ (.const _ _ _) => instSig_forgetTy
  | .mk _ (.fvar _ _) => Iff.rfl
  | .mk _ (.bvar _ _) => Iff.rfl
  | .mk _ (.app f a _) => and_congr (instSigTm_forgetAll f) (instSigTm_forgetAll a)
  | .mk _ (.abs _ x _) => and_congr Iff.rfl (instSigTm_forgetAll x)

theorem instSigTm_tmTySubst {S : OTName → Option HolType} (τ : String → HolType) :
    (t : Term) → InstSigTm S t → InstSigTm S (tmTySubst τ t)
  | .mk _ (.const _ _ _), h => instSig_inst h τ
  | .mk _ (.fvar _ _), _ => trivial
  | .mk _ (.bvar _ _), _ => trivial
  | .mk _ (.app f a _), h => ⟨instSigTm_tmTySubst τ f h.1, instSigTm_tmTySubst τ a h.2⟩
  | .mk _ (.abs _ x _), h => ⟨trivial, instSigTm_tmTySubst τ x h.2⟩

/-- Well-formedness of a latest-first definition DAG. -/
def LinkDAGWF : List OTName → List OTName → List LinkDef → Prop
  | _, _, [] => True
  | laterC, laterT, .cdef c rhs :: rest =>
    c ∉ laterC ∧ c ≠ eqName ∧
    forgetAll rhs = rhs ∧ CdefE rhs ∧
    TmNoConst (fun m => m = c ∨ m ∈ laterC) rhs ∧
    TmNoOp (fun m => m ∈ laterT) rhs ∧
    TyNoOp (fun m => m ∈ laterT) rhs.typeOf ∧
    InstSigTm (sigOf rest) rhs ∧
    LinkDAGWF (c :: laterC) laterT rest
  | laterC, laterT, .tdef tn a r vs pred :: rest =>
    tn ∉ laterT ∧ tn ≠ boolName ∧ tn ≠ arrowName ∧
    a ∉ laterC ∧ r ∉ laterC ∧ a ≠ r ∧
    a ≠ eqName ∧ r ≠ eqName ∧
    forgetAll pred = pred ∧ TdefE pred vs ∧
    TmNoConst (fun m => m = a ∨ m = r ∨ m ∈ laterC) pred ∧
    TmNoOp (fun m => m = tn ∨ m ∈ laterT) pred ∧
    TyNoOp (fun m => m = tn ∨ m ∈ laterT) (firstArg pred.typeOf) ∧
    InstSigTm (sigOf rest) pred ∧
    LinkDAGWF (a :: r :: laterC) (tn :: laterT) rest

def definedTyOps : List LinkDef → List OTName
  | [] => []
  | .cdef _ _ :: rest => definedTyOps rest
  | .tdef tn _ _ _ _ :: rest => tn :: definedTyOps rest

def definedConsts : List LinkDef → List OTName
  | [] => []
  | .cdef c _ :: rest => c :: definedConsts rest
  | .tdef _ a r _ _ :: rest => a :: r :: definedConsts rest

/-- No definition in `D` redefines any HOL base constant (`T, F, ~, /\, \/, ==>, !, ?, @`). -/
def NoBaseRedef (D : List LinkDef) : Prop :=
  ∀ c, c ∈ definedConsts D → c ∉ baseNames

theorem linkDAGWF_not_mem_later : {laterC laterT : List OTName} → {D : List LinkDef} →
    LinkDAGWF laterC laterT D →
    (∀ c, c ∈ definedConsts D → c ∉ laterC) ∧ (∀ tn, tn ∈ definedTyOps D → tn ∉ laterT)
  | _, _, [], _ => ⟨fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩
  | laterC, laterT, .cdef c rhs :: rest, h => by
    obtain ⟨hc, _, _, _, _, _, _, _, hrest⟩ := h
    obtain ⟨hC, hT⟩ := linkDAGWF_not_mem_later hrest
    refine ⟨fun m hm => ?_, hT⟩
    rcases List.mem_cons.mp hm with rfl | hm
    · exact hc
    · exact fun hl => hC m hm (List.mem_cons_of_mem _ hl)
  | laterC, laterT, .tdef tn a r vs pred :: rest, h => by
    obtain ⟨htn, _, _, ha, hr, _, _, _, _, _, _, _, _, _, hrest⟩ := h
    obtain ⟨hC, hT⟩ := linkDAGWF_not_mem_later hrest
    refine ⟨fun m hm => ?_, fun m hm => ?_⟩
    · rcases List.mem_cons.mp hm with rfl | hm
      · exact ha
      · rcases List.mem_cons.mp hm with rfl | hm
        · exact hr
        · exact fun hl => hC m hm (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hl))
    · rcases List.mem_cons.mp hm with rfl | hm
      · exact htn
      · exact fun hl => hT m hm (List.mem_cons_of_mem _ hl)

theorem linkDAGWF_not_base : {laterC laterT : List OTName} → {D : List LinkDef} →
    LinkDAGWF laterC laterT D →
    (∀ c, c ∈ definedConsts D → c ≠ eqName) ∧
    (∀ tn, tn ∈ definedTyOps D → tn ≠ boolName ∧ tn ≠ arrowName)
  | _, _, [], _ => ⟨fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩
  | laterC, laterT, .cdef c rhs :: rest, h => by
    obtain ⟨_, hce, _, _, _, _, _, _, hrest⟩ := h
    obtain ⟨hC, hT⟩ := linkDAGWF_not_base hrest
    refine ⟨fun m hm => ?_, hT⟩
    rcases List.mem_cons.mp hm with rfl | hm
    · exact hce
    · exact hC m hm
  | laterC, laterT, .tdef tn a r vs pred :: rest, h => by
    obtain ⟨_, ht1, ht2, _, _, _, hae, hre, _, _, _, _, _, _, hrest⟩ := h
    obtain ⟨hC, hT⟩ := linkDAGWF_not_base hrest
    refine ⟨fun m hm => ?_, fun m hm => ?_⟩
    · rcases List.mem_cons.mp hm with rfl | hm
      · exact hae
      · rcases List.mem_cons.mp hm with rfl | hm
        · exact hre
        · exact hC m hm
    · rcases List.mem_cons.mp hm with rfl | hm
      · exact ⟨ht1, ht2⟩
      · exact hT m hm

theorem mem_definedConsts_of_cdef {c : OTName} {F : Term} :
    {D : List LinkDef} → LinkDef.cdef c F ∈ D → c ∈ definedConsts D
  | [], h => by cases h
  | .cdef c' _ :: rest, h => by
    rcases List.mem_cons.mp h with he | h
    · cases he; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_definedConsts_of_cdef h)
  | .tdef _ _ _ _ _ :: rest, h => by
    rcases List.mem_cons.mp h with he | h
    · cases he
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (mem_definedConsts_of_cdef h))

theorem mem_defined_of_tdef {tn a r : OTName} {vs : List String} {P : Term} :
    {D : List LinkDef} → LinkDef.tdef tn a r vs P ∈ D →
    tn ∈ definedTyOps D ∧ a ∈ definedConsts D ∧ r ∈ definedConsts D
  | [], h => by cases h
  | .cdef _ _ :: rest, h => by
    rcases List.mem_cons.mp h with he | h
    · cases he
    · obtain ⟨h1, h2, h3⟩ := mem_defined_of_tdef h
      exact ⟨h1, List.mem_cons_of_mem _ h2, List.mem_cons_of_mem _ h3⟩
  | .tdef _ _ _ _ _ :: rest, h => by
    rcases List.mem_cons.mp h with he | h
    · cases he
      exact ⟨List.mem_cons_self, List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩
    · obtain ⟨h1, h2, h3⟩ := mem_defined_of_tdef h
      exact ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h2),
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h3)⟩

/-! ## The provenance-blind semantic model `linkModel D V` -/

structure LinkInterp where
  td : OTName → List Type → TDData
  const : (V : NeVar) → (O : OTName → List Type → Type) →
    (∀ n As, Nonempty (O n As)) → (n : OTName) → (T : HolType) → semTy V.1 (opLift O) T
  eqStd : ∀ V O hO α i j k,
    const V O hO eqName (arrowAt i α (arrowAt j α (boolAt k))) = fun x y => x = y

noncomputable def LinkInterp.op (I : LinkInterp) : OTName → List Type → Type :=
  fun n As => carOf (I.td n As)

theorem LinkInterp.opNe (I : LinkInterp) (n : OTName) (As : List Type) : Nonempty (I.op n As) :=
  carOf_ne (I.td n As)

noncomputable def LinkInterp.toModelAt (I : LinkInterp) (V : NeVar)
    (O : OTName → List Type → Type) (hO : ∀ n As, Nonempty (O n As)) : Model where
  var := V.1
  op := opLift O
  const := fun n _ T => I.const V O hO n T
  fvar := fun _ T => Classical.choice (semTy_nonempty V.1 (opLift O) V.2 (opLift_ne hO) T)
  eqStd := I.eqStd V O hO

noncomputable def LinkInterp.toModel (I : LinkInterp) (V : NeVar) : Model :=
  I.toModelAt V I.op I.opNe

/-- Base interpretation for `D = []`: `holBase` constants (provenance-blind) and `PUnit` types. -/
noncomputable def baseLinkInterp : LinkInterp where
  td := fun _ _ => dummyD
  const := fun V O hO n T =>
    cast (semTy_forgetTy V.1 O T) (holConst V (opLift O) (opLift_ne hO) n (forgetTy T))
  eqStd := by
    intro V O hO α i j k
    have hc : holConst V (opLift O) (opLift_ne hO) eqName
        (arrowAt 0 (forgetTy α) (arrowAt 0 (forgetTy α) (boolAt 0))) = fun x y => x = y :=
      holBase.eqStd V (opLift O) (opLift_ne hO) (forgetTy α) 0 0 0
    apply eq_of_heq
    refine (cast_heq _ _).trans ?_
    show HEq (holConst V (opLift O) (opLift_ne hO) eqName
        (arrowAt 0 (forgetTy α) (arrowAt 0 (forgetTy α) (boolAt 0))))
      (fun x y : semTy V.1 (opLift O) α => x = y)
    rw [hc]
    exact heq_eqFn (semTy_forgetTy V.1 O α)

/-- Denotation of a constant definition's right-hand side at a forgotten type `T`. -/
noncomputable def cdefVal (I : LinkInterp) (V : NeVar)
    (O : OTName → List Type → Type) (hO : ∀ n As, Nonempty (O n As))
    (rhs : Term) (T : HolType) : semTy V.1 (opLift O) T :=
  if h : ∃ (ty0 : HolType) (σ : String → HolType),
      Nonempty (Wt [] rhs ty0) ∧ tySubst σ ty0 = T then
    cast (congrArg (semTy V.1 (opLift O)) (Classical.choose_spec (Classical.choose_spec h)).2)
      (denote (I.toModelAt V O hO) (Γ := []) ()
        (instWtR (Classical.choose (Classical.choose_spec h))
          (Classical.choice (Classical.choose_spec (Classical.choose_spec h)).1)))
  else Classical.choice (semTy_nonempty V.1 (opLift O) V.2 (opLift_ne hO) T)

theorem cdefVal_spec (I : LinkInterp) (V : NeVar)
    (O : OTName → List Type → Type) (hO : ∀ n As, Nonempty (O n As))
    {rhs : Term} {ty0 : HolType} (w : Wt [] rhs ty0)
    (hcov : ∀ P, tyVarsAll P ty0 → TyIn P rhs) (σ : String → HolType) :
    HEq (cdefVal I V O hO rhs (tySubst σ ty0))
      (denote (I.toModelAt V O hO) (Γ := []) () (instWtR σ w)) := by
  have hex : ∃ (ty1 : HolType) (σ1 : String → HolType),
      Nonempty (Wt [] rhs ty1) ∧ tySubst σ1 ty1 = tySubst σ ty0 := ⟨ty0, σ, ⟨w⟩, rfl⟩
  have key : ∀ (ty1 : HolType) (σ1 : String → HolType) (w1 : Wt [] rhs ty1)
      (he : tySubst σ1 ty1 = tySubst σ ty0),
      HEq (cast (congrArg (semTy V.1 (opLift O)) he)
        (denote (I.toModelAt V O hO) (Γ := []) () (instWtR σ1 w1)))
        (denote (I.toModelAt V O hO) (Γ := []) () (instWtR σ w)) := by
    intro ty1 σ1 w1 he
    have h1 : ty1 = ty0 := wt_unique w1 w
    subst h1
    have hag := agree_of_tySubst ty1 he
    have htm : tmTySubst σ1 rhs = tmTySubst σ rhs :=
      tmTySubst_agree w (hcov _ hag) (fun _ hx => by cases hx)
    refine (cast_heq _ _).trans ?_
    exact denote_heq_of_eq (I.toModelAt V O hO) htm he (instWtR σ1 w1) (instWtR σ w) ()
  unfold cdefVal
  rw [dite_eq_left hex]
  exact key _ _ _ (Classical.choose_spec (Classical.choose_spec hex)).2

/-- Extend `I` by one constant definition `cdef c rhs`. -/
noncomputable def extConstInterp (I : LinkInterp) (c : OTName) (rhs : Term) (hc : c ≠ eqName) :
    LinkInterp where
  td := I.td
  const := fun V O hO n T =>
    if n = c then
      cast (semTy_forgetTy V.1 O T) (cdefVal I V O hO rhs (forgetTy T))
    else I.const V O hO n T
  eqStd := by
    intro V O hO α i j k
    rw [ite_eq_right hc.symm]
    exact I.eqStd V O hO α i j k

/-- Abstraction map for a `tdef` in `LinkInterp`, reading the argument types from `forgetTy T`. -/
noncomputable def linkAbsVal (td : OTName → List Type → TDData) (V : NeVar)
    (O : OTName → List Type → Type) (hO : ∀ n As, Nonempty (O n As))
    (tname : OTName) (T : HolType) : semTy V.1 (opLift O) T :=
  match absArgs (forgetTy T) with
  | some args =>
    let d := td tname (semTyList V.1 (opLift O) args)
    if hc : semTy V.1 (opLift O) T = (d.R → carOf d) then
      cast hc.symm (absMap d)
    else Classical.choice (semTy_nonempty V.1 (opLift O) V.2 (opLift_ne hO) T)
  | none => Classical.choice (semTy_nonempty V.1 (opLift O) V.2 (opLift_ne hO) T)

/-- Representation map for a `tdef` in `LinkInterp`, reading the argument types from `forgetTy T`. -/
noncomputable def linkRepVal (td : OTName → List Type → TDData) (V : NeVar)
    (O : OTName → List Type → Type) (hO : ∀ n As, Nonempty (O n As))
    (tname : OTName) (T : HolType) : semTy V.1 (opLift O) T :=
  match repArgs (forgetTy T) with
  | some args =>
    let d := td tname (semTyList V.1 (opLift O) args)
    if hc : semTy V.1 (opLift O) T = (carOf d → d.R) then
      cast hc.symm (repMap d)
    else Classical.choice (semTy_nonempty V.1 (opLift O) V.2 (opLift_ne hO) T)
  | none => Classical.choice (semTy_nonempty V.1 (opLift O) V.2 (opLift_ne hO) T)

/-- Subset data for a `tdef tn a r vs pred` over prefix interpretation `I`. -/
noncomputable def tdefData (I : LinkInterp) (vs : List String) (pred : Term) (As : List Type) :
    TDData :=
  if h : ∀ A, A ∈ As → Nonempty A then
    let V_As : NeVar := ⟨bindV vs As, bindV_ne vs As h⟩
    ⟨semTy V_As.1 (opLift I.op) (firstArg pred.typeOf),
      fun y =>
        if hw : Nonempty (Wt [] pred (arrowAt 0 (firstArg pred.typeOf) (boolAt 0))) then
          appPred (denote (I.toModel V_As) (Γ := []) () (Classical.choice hw)) y
        else False,
      semTy_nonempty _ _ V_As.2 (opLift_ne I.opNe) _⟩
  else dummyD

/-- Extend `I` by one type definition `tdef tn a r vs pred`. -/
noncomputable def extTypeInterp (I : LinkInterp) (tn a r : OTName) (vs : List String) (pred : Term)
    (ha : a ≠ eqName) (hr : r ≠ eqName) : LinkInterp :=
  let td' : OTName → List Type → TDData := fun n As =>
    if n = tn then tdefData I vs pred As else I.td n As
  { td := td'
    const := fun V O hO n T =>
      if n = a then linkAbsVal td' V O hO tn T
      else if n = r then linkRepVal td' V O hO tn T
      else I.const V O hO n T
    eqStd := by
      intro V O hO α i j k
      rw [ite_eq_right ha.symm, ite_eq_right hr.symm]
      exact I.eqStd V O hO α i j k }

/-- The interpretation built by recursion along a latest-first DAG `D`. -/
noncomputable def linkInterp : List LinkDef → LinkInterp
  | [] => baseLinkInterp
  | .cdef c rhs :: rest =>
    if h : c ≠ eqName then extConstInterp (linkInterp rest) c rhs h else linkInterp rest
  | .tdef tn a r vs pred :: rest =>
    if h : a ≠ eqName ∧ r ≠ eqName then
      extTypeInterp (linkInterp rest) tn a r vs pred h.1 h.2
    else linkInterp rest

/-- The canonical provenance-blind model of a DAG `D` at carrier assignment `V`. -/
noncomputable def linkModel (D : List LinkDef) (V : NeVar) : Model :=
  (linkInterp D).toModel V

theorem linkInterp_cdef {c : OTName} {rhs : Term} {rest : List LinkDef} (hc : c ≠ eqName) :
    linkInterp (.cdef c rhs :: rest) = extConstInterp (linkInterp rest) c rhs hc :=
  dite_eq_left hc

theorem linkInterp_tdef {tn a r : OTName} {vs : List String} {pred : Term} {rest : List LinkDef}
    (ha : a ≠ eqName) (hr : r ≠ eqName) :
    linkInterp (.tdef tn a r vs pred :: rest) =
      extTypeInterp (linkInterp rest) tn a r vs pred ha hr :=
  dite_eq_left ⟨ha, hr⟩

/-! ## Unconditional provenance-blindness of `linkInterp D` -/

theorem cast_forgetTy_idem {V : VarInterp} {O : OTName → List Type → Type}
    {f : (T : HolType) → semTy V (opLift O) T} (T : HolType) :
    HEq (cast (semTy_forgetTy V O T) (f (forgetTy T)))
      (cast (semTy_forgetTy V O (forgetTy T)) (f (forgetTy (forgetTy T)))) := by
  have h1 : HEq (cast (semTy_forgetTy V O T) (f (forgetTy T))) (f (forgetTy T)) := cast_heq _ _
  have h2 : HEq (f (forgetTy (forgetTy T)))
      (cast (semTy_forgetTy V O (forgetTy T)) (f (forgetTy (forgetTy T)))) := (cast_heq _ _).symm
  have h3 : HEq (f (forgetTy T)) (f (forgetTy (forgetTy T))) := by rw [forgetTy_idem]
  exact h1.trans (h3.trans h2)

/-- Every constant interpretation in `linkInterp D` depends only on `forgetTy T`. -/
theorem linkInterp_const_forget (D : List LinkDef) (V : NeVar)
    (O : OTName → List Type → Type) (hO : ∀ n As, Nonempty (O n As))
    (n : OTName) (T : HolType) :
    HEq ((linkInterp D).const V O hO n T) ((linkInterp D).const V O hO n (forgetTy T)) := by
  induction D with
  | nil =>
    simp only [linkInterp, baseLinkInterp]
    exact cast_forgetTy_idem (f := holConst V (opLift O) (opLift_ne hO) n) T
  | cons d rest ih =>
    cases d with
    | cdef c rhs =>
      by_cases hc : c ≠ eqName
      · rw [linkInterp_cdef hc]
        simp only [extConstInterp]
        by_cases hnc : n = c
        · rw [ite_eq_left hnc, ite_eq_left hnc]
          exact cast_forgetTy_idem (f := cdefVal (linkInterp rest) V O hO rhs) T
        · rw [ite_eq_right hnc, ite_eq_right hnc]
          exact ih
      · rw [linkInterp, dite_eq_right hc]
        exact ih
    | tdef tn a r vs pred =>
      by_cases har : a ≠ eqName ∧ r ≠ eqName
      · rw [linkInterp_tdef har.1 har.2]
        simp only [extTypeInterp]
        by_cases hna : n = a
        · rw [ite_eq_left hna, ite_eq_left hna]
          unfold linkAbsVal
          rw [forgetTy_idem]
          cases absArgs (forgetTy T) with
          | none => exact heq_choice (semTy_forgetTy V.1 O T).symm _ _
          | some args =>
            exact dite_map_heq rfl (semTy_forgetTy V.1 O T).symm (fun d => d.R → carOf d) absMap
              _ _ (heq_choice (semTy_forgetTy V.1 O T).symm _ _)
        · rw [ite_eq_right hna, ite_eq_right hna]
          by_cases hnr : n = r
          · rw [ite_eq_left hnr, ite_eq_left hnr]
            unfold linkRepVal
            rw [forgetTy_idem]
            cases repArgs (forgetTy T) with
            | none => exact heq_choice (semTy_forgetTy V.1 O T).symm _ _
            | some args =>
              exact dite_map_heq rfl (semTy_forgetTy V.1 O T).symm (fun d => carOf d → d.R) repMap
                _ _ (heq_choice (semTy_forgetTy V.1 O T).symm _ _)
          · rw [ite_eq_right hnr, ite_eq_right hnr]
            exact ih
      · rw [linkInterp, dite_eq_right har]
        exact ih

/-- Environments agreeing under `forgetTy`. -/
def EnvF (V : VarInterp) (O : OTName → List Type → Type) :
    (Γ : List HolType) → Env V (opLift O) Γ → Env V (opLift O) (Γ.map forgetTy) → Prop
  | [], _, _ => True
  | _ :: Γ, ρ₁, ρ₂ => HEq ρ₁.1 ρ₂.1 ∧ EnvF V O Γ ρ₁.2 ρ₂.2

theorem envGet_forget {V : VarInterp} {O : OTName → List Type → Type} :
    (Γ : List HolType) → (ρ₁ : Env V (opLift O) Γ) → (ρ₂ : Env V (opLift O) (Γ.map forgetTy)) →
    EnvF V O Γ ρ₁ ρ₂ → (i : Nat) → (ty : HolType) → (h : Γ[i]? = some ty) →
    (h' : (Γ.map forgetTy)[i]? = some (forgetTy ty)) →
    HEq (envGet Γ ρ₁ i ty h) (envGet (Γ.map forgetTy) ρ₂ i (forgetTy ty) h')
  | [], _, _, _, _, _, h, _ => by simp at h
  | a :: _, ρ₁, ρ₂, hρ, 0, ty, h, _ => by
    have : a = ty := by simpa using h
    subst this
    exact hρ.1
  | _ :: Γ, ρ₁, ρ₂, hρ, i + 1, ty, h, h' =>
    envGet_forget Γ ρ₁.2 ρ₂.2 hρ.2 i ty (List.getElem?_cons_succ ▸ h)
      (List.getElem?_cons_succ ▸ h')

/-- General provenance-blindness of denotation for any model whose operator table is `opLift O`
and whose constant interpretation is invariant under `forgetTy`. -/
theorem denote_forgetAll_model {M : Model} {O : OTName → List Type → Type}
    (hO : M.op = opLift O)
    (hconst : ∀ n p ty, HEq (M.const n p ty) (M.const n .undef (forgetTy ty)))
    (φ₁ φ₂ : (n : OTName) → (ty : HolType) → semTy M.var M.op ty)
    {Γ : List HolType} {t : Term} {ty : HolType} (w : Wt Γ t ty)
    (hfv : leafAll (fun _ _ _ => True) (fun n ty => HEq (φ₁ n ty) (φ₂ n (forgetTy ty)))
      (fun _ => True) t)
    (ρ₁ : Env M.var M.op Γ) (ρ₂ : Env M.var M.op (Γ.map forgetTy))
    (hρ : EnvF M.var O Γ (hO ▸ ρ₁) (hO ▸ ρ₂)) :
    HEq (denote (M.setFvar φ₁) ρ₁ w) (denote (M.setFvar φ₂) ρ₂ (forgetAllWt w)) := by
  cases M with
  | mk V Op C F E =>
    simp only at hO
    subst hO
    induction w with
    | bvar Γ i ty id h =>
      simp only [forgetAllWt, denote]
      exact envGet_forget Γ ρ₁ ρ₂ hρ i ty h _
    | fvar Γ n ty id =>
      simp only [forgetAllWt, denote, Model.setFvar]
      exact hfv
    | const Γ n p ty id =>
      simp only [forgetAllWt, denote, Model.setFvar]
      exact hconst n p ty
    | app Γ f a dom cod iArr id wf wa ihf iha =>
      simp only [forgetAllWt, denote]
      exact heq_app (semTy_forgetTy V O dom).symm (semTy_forgetTy V O cod).symm
        (ihf hfv.1 ρ₁ ρ₂ hρ) (iha hfv.2 ρ₁ ρ₂ hρ)
    | abs Γ body bty cod iArr id wb ih =>
      simp only [forgetAllWt, denote]
      exact heq_fun (semTy_forgetTy V O bty).symm (semTy_forgetTy V O cod).symm
        fun v v' hv => ih hfv.2 (envWith _ v ρ₁) (envWith _ v' ρ₂) ⟨hv, hρ⟩

/-- A reindexed `linkModel` is still provenance-blind on constants. -/
theorem linkModel_reindex_const_forget (D : List LinkDef) (V : NeVar) (σ : String → HolType)
    (n : OTName) (p : CProv) (T : HolType) :
    HEq (((linkModel D V).reindex σ).const n p T)
      (((linkModel D V).reindex σ).const n .undef (forgetTy T)) := by
  simp only [Model.reindex, linkModel, LinkInterp.toModel, LinkInterp.toModelAt]
  have hc1 := cast_heq (semTy_tySubst V.1 (opLift (linkInterp D).op) σ T)
    ((linkInterp D).const V (linkInterp D).op (linkInterp D).opNe n (tySubst σ T))
  have hc2 := cast_heq (semTy_tySubst V.1 (opLift (linkInterp D).op) σ (forgetTy T))
    ((linkInterp D).const V (linkInterp D).op (linkInterp D).opNe n (tySubst σ (forgetTy T)))
  have h1 := linkInterp_const_forget D V (linkInterp D).op (linkInterp D).opNe n (tySubst σ T)
  have h2 := linkInterp_const_forget D V (linkInterp D).op (linkInterp D).opNe n (tySubst σ (forgetTy T))
  have hf : forgetTy (tySubst σ T) = forgetTy (tySubst σ (forgetTy T)) := by
    rw [forgetTy_tySubst, forgetTy_tySubst, forgetTy_idem]
  have hmid : HEq ((linkInterp D).const V (linkInterp D).op (linkInterp D).opNe n (forgetTy (tySubst σ T)))
      ((linkInterp D).const V (linkInterp D).op (linkInterp D).opNe n (forgetTy (tySubst σ (forgetTy T)))) := by
    rw [hf]
  exact hc1.trans (h1.trans (hmid.trans (h2.symm.trans hc2.symm)))

/-- Any boolean term holds in a provenance-blind model iff its `forgetAll` holds under matching
valuations. -/
theorem holds_forgetAll_of_wt {M : Model} {O : OTName → List Type → Type}
    (hO : M.op = opLift O)
    (hconst : ∀ n p ty, HEq (M.const n p ty) (M.const n .undef (forgetTy ty)))
    (φ₁ φ₂ : (n : OTName) → (ty : HolType) → semTy M.var M.op ty)
    {t : Term} (w : Wt [] t (boolAt 0))
    (hfv : leafAll (fun _ _ _ => True) (fun n ty => HEq (φ₁ n ty) (φ₂ n (forgetTy ty)))
      (fun _ => True) t) :
    Holds (M.setFvar φ₁) t ↔ Holds (M.setFvar φ₂) (forgetAll t) := by
  rw [holds_of_wt _ w, holds_of_wt _ (forgetAllWt w)]
  unfold holds
  have he := denote_forgetAll_model hO hconst φ₁ φ₂ w hfv () () (by cases M; simp only at hO; subst hO; trivial)
  exact (eq_of_heq he) ▸ Iff.rfl

theorem leafAll_fvar_of_not_free {P : OTName → HolType → Prop} :
    (t : Term) → (∀ n ty, ¬ fvFree n ty t → P n ty) →
    leafAll (fun _ _ _ => True) P (fun _ => True) t
  | .mk _ (.const _ _ _), _ => trivial
  | .mk _ (.fvar n ty), h => h n ty (fun hf => hf ⟨rfl, rfl⟩)
  | .mk _ (.bvar _ _), _ => trivial
  | .mk _ (.app f a _), h =>
    ⟨leafAll_fvar_of_not_free f (fun n ty hf => h n ty fun ha => hf ha.1),
     leafAll_fvar_of_not_free a (fun n ty hf => h n ty fun ha => hf ha.2)⟩
  | .mk _ (.abs _ x _), h =>
    ⟨trivial, leafAll_fvar_of_not_free x (fun n ty hf => h n ty fun ha => hf ha.2)⟩

/-- Unconditionally, if a well-typed sequent holds in `linkModel D V` (at every type instance
and valuation), its `forgetAll` erasure also holds there. -/
theorem sat_forgetAll_of_sat (D : List LinkDef) (V : NeVar) {hs : List Term} {c : Term}
    (hc : IsBool c) (hh : ∀ h, h ∈ hs → IsBool h)
    (hsat : Sat [(hs, c)] (linkModel D V)) :
    Sat [(hs.map forgetAll, forgetAll c)] (linkModel D V) := by
  have step : ∀ (M : Model), M.op = opLift (linkInterp D).op →
      (∀ n p ty, HEq (M.const n p ty) (M.const n .undef (forgetTy ty))) →
      (∀ φ, SeqTrue (M.setFvar φ) hs c) →
      ∀ φ, SeqTrue (M.setFvar φ) (hs.map forgetAll) (forgetAll c) := by
    intro M hO hconst hseq φ hhyps
    obtain ⟨wc⟩ := hc
    let φ₁ : (n : OTName) → (ty : HolType) → semTy M.var M.op ty :=
      fun n ty => cast (by rw [hO]; exact semTy_forgetTy M.var (linkInterp D).op ty) (φ n (forgetTy ty))
    have hfv : ∀ t, leafAll (fun _ _ _ => True) (fun n ty => HEq (φ₁ n ty) (φ n (forgetTy ty)))
        (fun _ => True) t := fun t =>
      leafAll_fvar_of_not_free t (fun n ty _ => cast_heq _ _)
    have hC := hseq φ₁ fun x hx => by
      obtain ⟨wx⟩ := hh x hx
      exact (holds_forgetAll_of_wt hO hconst φ₁ φ wx (hfv x)).mpr
        (hhyps (forgetAll x) (List.mem_map_of_mem hx))
    exact (holds_forgetAll_of_wt hO hconst φ₁ φ wc (hfv c)).mp hC
  refine ⟨fun φ q hq => ?_, fun σ φ q hq => ?_⟩
  · rw [List.mem_singleton] at hq; subst hq
    exact step (linkModel D V) rfl (fun n _ ty => linkInterp_const_forget D V _ _ n ty)
      (fun φ' => hsat.1 φ' (hs, c) List.mem_cons_self) φ
  · rw [List.mem_singleton] at hq; subst hq
    exact step ((linkModel D V).reindex σ) rfl (linkModel_reindex_const_forget D V σ)
      (fun φ' => hsat.2 σ φ' (hs, c) List.mem_cons_self) φ

/-- No two free variables in `ts` share a name with distinct types that collapse under `forgetTy`. -/
def NoFvCollision (ts : List Term) : Prop :=
  ∀ n ty₁ ty₂,
    (∃ t, t ∈ ts ∧ ¬ fvFree n ty₁ t) →
    (∃ t, t ∈ ts ∧ ¬ fvFree n ty₂ t) →
    forgetTy ty₁ = forgetTy ty₂ → ty₁ = ty₂

/-- Conversely, when a sequent has no free-variable collision under `forgetTy`, truth of its
`forgetAll` erasure in `linkModel D V` implies truth of the original sequent. -/
theorem sat_of_forgetAll (D : List LinkDef) (V : NeVar) {hs : List Term} {c : Term}
    (hc : IsBool c) (hh : ∀ h, h ∈ hs → IsBool h)
    (hnc : NoFvCollision (c :: hs))
    (hsat : Sat [(hs.map forgetAll, forgetAll c)] (linkModel D V)) :
    Sat [(hs, c)] (linkModel D V) := by
  have step : ∀ (M : Model), M.op = opLift (linkInterp D).op →
      (∀ n p ty, HEq (M.const n p ty) (M.const n .undef (forgetTy ty))) →
      (∀ φ, SeqTrue (M.setFvar φ) (hs.map forgetAll) (forgetAll c)) →
      ∀ φ, SeqTrue (M.setFvar φ) hs c := by
    intro M hO hconst hseq φ hhyps
    obtain ⟨wc⟩ := hc
    let φ₂ : (n : OTName) → (ty : HolType) → semTy M.var M.op ty :=
      fun n ty =>
        if h : ∃ ty₀, (∃ t, t ∈ c :: hs ∧ ¬ fvFree n ty₀ t) ∧ forgetTy ty₀ = ty then
          let ty₀ := Classical.choose h
          let h₀ := Classical.choose_spec h
          cast (by rw [← h₀.2, hO]; exact (semTy_forgetTy M.var (linkInterp D).op ty₀).symm)
            (φ n ty₀)
        else φ n ty
    have hfv_mem : ∀ {t}, t ∈ c :: hs →
        leafAll (fun _ _ _ => True) (fun n ty => HEq (φ n ty) (φ₂ n (forgetTy ty)))
          (fun _ => True) t := by
      intro t ht
      refine leafAll_fvar_of_not_free t fun n ty hnf => ?_
      have hex : ∃ ty₀, (∃ t', t' ∈ c :: hs ∧ ¬ fvFree n ty₀ t') ∧ forgetTy ty₀ = forgetTy ty :=
        ⟨ty, ⟨t, ht, hnf⟩, rfl⟩
      show HEq (φ n ty) (φ₂ n (forgetTy ty))
      dsimp only [φ₂]
      rw [dite_eq_left hex]
      have huniq : Classical.choose hex = ty :=
        hnc n _ ty (Classical.choose_spec hex).1 ⟨t, ht, hnf⟩ (Classical.choose_spec hex).2
      have hheq : HEq (φ n ty) (φ n (Classical.choose hex)) := by rw [huniq]
      exact hheq.trans (cast_heq _ _).symm
    have hC := hseq φ₂ fun y hy => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      obtain ⟨wx⟩ := hh x hx
      exact (holds_forgetAll_of_wt hO hconst φ φ₂ wx (hfv_mem (List.mem_cons_of_mem _ hx))).mp
        (hhyps x hx)
    exact (holds_forgetAll_of_wt hO hconst φ φ₂ wc (hfv_mem List.mem_cons_self)).mpr hC
  refine ⟨fun φ q hq => ?_, fun σ φ q hq => ?_⟩
  · rw [List.mem_singleton] at hq; subst hq
    exact step (linkModel D V) rfl (fun n _ ty => linkInterp_const_forget D V _ _ n ty)
      (fun φ' => hsat.1 φ' _ List.mem_cons_self) φ
  · rw [List.mem_singleton] at hq; subst hq
    exact step ((linkModel D V).reindex σ) rfl (linkModel_reindex_const_forget D V σ)
      (fun φ' => hsat.2 σ φ' _ List.mem_cons_self) φ

/-! ## Agreement between models and coherence under type instantiation -/

/-- Agreement of two models that share carriers and agree on all constants appearing in `t`. -/
theorem denote_congr_const {M₁ M₂ : Model} (hV : M₁.var = M₂.var) (hO : M₁.op = M₂.op)
    (hfv : ∀ n ty, HEq (M₁.fvar n ty) (M₂.fvar n ty))
    {Γ : List HolType} {t : Term} {ty : HolType} (w : Wt Γ t ty)
    (hc : leafAll (fun n p ty => HEq (M₁.const n p ty) (M₂.const n p ty))
      (fun _ _ => True) (fun _ => True) t)
    (ρ₁ : Env M₁.var M₁.op Γ) (ρ₂ : Env M₂.var M₂.op Γ) (hρ : HEq ρ₁ ρ₂) :
    HEq (denote M₁ ρ₁ w) (denote M₂ ρ₂ w) := by
  cases M₁; cases M₂
  simp only at hV hO
  subst hV hO
  cases hρ
  apply heq_of_eq
  induction w with
  | bvar _ _ _ _ _ => rfl
  | fvar _ n ty _ => exact eq_of_heq (hfv n ty)
  | const _ n p ty _ => exact eq_of_heq hc
  | app _ f a dom cod iArr id wf wa ihf iha =>
    simp only [denote]
    rw [ihf ρ₁ hc.1, iha ρ₁ hc.2]
  | abs _ body bty cod iArr id wb ih =>
    simp only [denote]
    funext v
    exact ih (envWith bty v ρ₁) hc.2

theorem linkInterp_toModelAt_agree_cdef {I : LinkInterp} {c : OTName} {rhs : Term} (hc : c ≠ eqName)
    (V : NeVar) (O : OTName → List Type → Type) (hO : ∀ n As, Nonempty (O n As))
    {t : Term} {ty : HolType} (w : Wt [] t ty) (hnc : TmNoConst (fun m => m = c) t) :
    denote ((extConstInterp I c rhs hc).toModelAt V O hO) (Γ := []) () w =
      denote (I.toModelAt V O hO) (Γ := []) () w := by
  apply eq_of_heq
  refine denote_congr_const (M₁ := (extConstInterp I c rhs hc).toModelAt V O hO)
    (M₂ := I.toModelAt V O hO) rfl rfl (fun _ _ => HEq.rfl) w ?_ () () HEq.rfl
  exact leafAll_mono (fun n _ ty hn => by
    simp only [LinkInterp.toModelAt, extConstInterp, ite_eq_right hn]; exact HEq.rfl)
    (fun _ _ _ => trivial) (fun _ _ => trivial) t hnc

theorem linkInterp_toModelAt_agree_tdef {I : LinkInterp} {tn a r : OTName} {vs : List String}
    {pred : Term} (ha : a ≠ eqName) (hr : r ≠ eqName)
    (V : NeVar) (O : OTName → List Type → Type) (hO : ∀ n As, Nonempty (O n As))
    {t : Term} {ty : HolType} (w : Wt [] t ty) (hnc : TmNoConst (fun m => m = a ∨ m = r) t) :
    denote ((extTypeInterp I tn a r vs pred ha hr).toModelAt V O hO) (Γ := []) () w =
      denote (I.toModelAt V O hO) (Γ := []) () w := by
  apply eq_of_heq
  refine denote_congr_const (M₁ := (extTypeInterp I tn a r vs pred ha hr).toModelAt V O hO)
    (M₂ := I.toModelAt V O hO) rfl rfl (fun _ _ => HEq.rfl) w ?_ () () HEq.rfl
  exact leafAll_mono (fun n _ ty hn => by
    have h1 : n ≠ a := fun h => hn (Or.inl h)
    have h2 : n ≠ r := fun h => hn (Or.inr h)
    simp only [LinkInterp.toModelAt, extTypeInterp, ite_eq_right h1, ite_eq_right h2]; exact HEq.rfl)
    (fun _ _ _ => trivial) (fun _ _ => trivial) t hnc

/-- Environments agreeing under type substitution `σ` and operator tables `O₁, O₂`. -/
def EnvL (V₁ V₂ : NeVar) (O₁ O₂ : OTName → List Type → Type) (σ : String → HolType) :
    (Γ : List HolType) → Env V₁.1 (opLift O₁) (Γ.map (tySubst σ)) → Env V₂.1 (opLift O₂) Γ → Prop
  | [], _, _ => True
  | _ :: Γ, ρ₁, ρ₂ => HEq ρ₁.1 ρ₂.1 ∧ EnvL V₁ V₂ O₁ O₂ σ Γ ρ₁.2 ρ₂.2

theorem envGet_L {V₁ V₂ : NeVar} {O₁ O₂ : OTName → List Type → Type} {σ : String → HolType} :
    (Γ : List HolType) → (ρ₁ : Env V₁.1 (opLift O₁) (Γ.map (tySubst σ))) →
    (ρ₂ : Env V₂.1 (opLift O₂) Γ) → EnvL V₁ V₂ O₁ O₂ σ Γ ρ₁ ρ₂ →
    (i : Nat) → (ty : HolType) → (h : Γ[i]? = some ty) →
    (h' : (Γ.map (tySubst σ))[i]? = some (tySubst σ ty)) →
    HEq (envGet (Γ.map (tySubst σ)) ρ₁ i (tySubst σ ty) h') (envGet Γ ρ₂ i ty h)
  | [], _, _, _, _, _, h, _ => by simp at h
  | a :: _, ρ₁, ρ₂, hρ, 0, ty, h, _ => by
    have : a = ty := by simpa using h
    subst this
    exact hρ.1
  | _ :: Γ, ρ₁, ρ₂, hρ, i + 1, ty, h, h' =>
    envGet_L Γ ρ₁.2 ρ₂.2 hρ.2 i ty (List.getElem?_cons_succ ▸ h)
      (List.getElem?_cons_succ ▸ h')

/-- Carrier agreement under `tySubst σ` when `O₁, O₂` agree off `bad` and variables match. -/
theorem carrier_coh_L (V₁ V₂ : NeVar) (O₁ O₂ : OTName → List Type → Type)
    {bad : OTName → Prop} (hO : ∀ n As, ¬ bad n → O₁ n As = O₂ n As)
    (σ : String → HolType) {X : String → Prop}
    (hX : ∀ v, X v → semTy V₁.1 (opLift O₁) (σ v) = V₂.1 v)
    (T : HolType) (hXv : tyVarsAll X T) (hno : TyNoOp bad T) :
    semTy V₁.1 (opLift O₁) (tySubst σ T) = semTy V₂.1 (opLift O₂) T := by
  rw [semTy_tySubst, semTy_congrV (varInst V₁.1 (opLift O₁) σ) V₂.1 _ T (tyVarsAll_mono hX T hXv)]
  exact semTy_congrOp V₂.1 O₁ O₂ hO T hno

mutual
theorem tyAll_carrier_coh_L (V₁ V₂ : NeVar) (O₁ O₂ : OTName → List Type → Type)
    {bad : OTName → Prop} (hO : ∀ n As, ¬ bad n → O₁ n As = O₂ n As)
    (σ : String → HolType) {X : String → Prop}
    (hX : ∀ v, X v → semTy V₁.1 (opLift O₁) (σ v) = V₂.1 v) :
    (T : HolType) → tyVarsAll X T → TyNoOp bad T →
    TyAll (fun U => semTy V₁.1 (opLift O₁) (tySubst σ U) = semTy V₂.1 (opLift O₂) U) T
  | .mk _ (.var _), hXv, hno => by
    simp only [TyAll]
    exact carrier_coh_L V₁ V₂ O₁ O₂ hO σ hX _ hXv hno
  | .mk _ (.op _ _ args), hXv, ⟨hn, ha⟩ => by
    simp only [TyAll]
    exact ⟨carrier_coh_L V₁ V₂ O₁ O₂ hO σ hX _ hXv ⟨hn, ha⟩,
      tyAllList_carrier_coh_L V₁ V₂ O₁ O₂ hO σ hX args hXv ha⟩

theorem tyAllList_carrier_coh_L (V₁ V₂ : NeVar) (O₁ O₂ : OTName → List Type → Type)
    {bad : OTName → Prop} (hO : ∀ n As, ¬ bad n → O₁ n As = O₂ n As)
    (σ : String → HolType) {X : String → Prop}
    (hX : ∀ v, X v → semTy V₁.1 (opLift O₁) (σ v) = V₂.1 v) :
    (ts : List HolType) → tyVarsAllList X ts → TyNoOpList bad ts →
    ∀ a, a ∈ ts → TyAll (fun U => semTy V₁.1 (opLift O₁) (tySubst σ U) = semTy V₂.1 (opLift O₂) U) a
  | [], _, _, _, h => by cases h
  | t :: ts, hxv, hna, a, ha' => by
    cases ha' with
    | head => exact tyAll_carrier_coh_L V₁ V₂ O₁ O₂ hO σ hX t hxv.1 hna.1
    | tail _ ha' => exact tyAllList_carrier_coh_L V₁ V₂ O₁ O₂ hO σ hX ts hxv.2 hna.2 a ha'
end

theorem tyAll_forgetTy_of_tyAll (V₁ V₂ : NeVar) (O₁ O₂ : OTName → List Type → Type)
    (σ : String → HolType) :
    (U : HolType) →
    TyAll (fun W => semTy V₁.1 (opLift O₁) (tySubst σ W) = semTy V₂.1 (opLift O₂) W) U →
    TyAll (fun W => semTy V₁.1 (opLift O₁) (tySubst (fun v => forgetTy (σ v)) W) =
      semTy V₂.1 (opLift O₂) W) (forgetTy U)
  | .mk _ (.var v), hA => by
    simp only [forgetTy, TyAll, tySubst] at hA ⊢
    exact (semTy_forgetTy V₁.1 O₁ (σ v)).trans hA
  | .mk i (.op nm p args), hA => by
    simp only [TyAll] at hA
    simp only [forgetTy, TyAll]
    refine ⟨?_, ?_⟩
    · have h1 : semTy V₁.1 (opLift O₁) (tySubst (fun v => forgetTy (σ v)) (forgetTy (.mk i (.op nm p args)))) =
          semTy V₁.1 (opLift O₁) (tySubst σ (.mk i (.op nm p args))) := by
        rw [← forgetTy_tySubst σ (.mk i (.op nm p args)), semTy_forgetTy]
      have h2 : semTy V₂.1 (opLift O₂) (forgetTy (.mk i (.op nm p args))) =
          semTy V₂.1 (opLift O₂) (.mk i (.op nm p args)) := semTy_forgetTy V₂.1 O₂ _
      exact h1.trans (hA.1.trans h2.symm)
    · intro a ha
      rw [forgetTyList_eq_map, List.mem_map] at ha
      obtain ⟨b, hb, rfl⟩ := ha
      exact tyAll_forgetTy_of_tyAll V₁ V₂ O₁ O₂ σ b (hA.2 b hb)

mutual
theorem tyAll_vars_of_inst {P : HolType → Prop} {τ : String → HolType} :
    (U : HolType) → TyAll P (tySubst τ U) → tyVarsAll (fun v => TyAll P (τ v)) U
  | .mk _ (.var _), h => h
  | .mk _ (.op _ _ args), h => by
    simp only [tySubst, TyAll] at h
    exact tyAllList_vars_of_inst args h.2

theorem tyAllList_vars_of_inst {P : HolType → Prop} {τ : String → HolType} :
    (as : List HolType) → (∀ a, a ∈ tySubstList τ as → TyAll P a) →
    tyVarsAllList (fun v => TyAll P (τ v)) as
  | [], _ => trivial
  | a :: as, hL =>
    ⟨tyAll_vars_of_inst a (hL _ List.mem_cons_self),
     tyAllList_vars_of_inst as (fun x hx => hL x (List.mem_cons_of_mem _ hx))⟩
end

mutual
theorem tyAll_of_inst {V₁ V₂ : NeVar} {O₁ O₂ : OTName → List Type → Type}
    {bad : OTName → Prop} (hO : ∀ n As, ¬ bad n → O₁ n As = O₂ n As)
    {σ τ : String → HolType} :
    (U : HolType) → TyNoOp bad U →
    tyVarsAll (fun v => TyAll (fun W => semTy V₁.1 (opLift O₁) (tySubst σ W) =
      semTy V₂.1 (opLift O₂) W) (τ v)) U →
    TyAll (fun W => semTy V₁.1 (opLift O₁) (tySubst σ W) = semTy V₂.1 (opLift O₂) W) (tySubst τ U)
  | .mk _ (.var _), _, hv => hv
  | .mk i (.op nm p args), ⟨hn, ha⟩, hv => by
    have sub := tyAllList_of_inst hO args ha hv
    have hlist : semTyList V₁.1 (opLift O₁) (tySubstList σ (tySubstList τ args)) =
        semTyList V₂.1 (opLift O₂) (tySubstList τ args) := by
      clear hn ha hv
      generalize tySubstList τ args = ts at sub ⊢
      induction ts with
      | nil => rfl
      | cons x xs ih =>
        simp only [tySubstList, semTyList]
        rw [tyAll_self x (sub x List.mem_cons_self)]
        exact congrArg (semTy V₂.1 (opLift O₂) x :: ·)
          (ih (fun y hy => sub y (List.mem_cons_of_mem _ hy)))
    have hself : semTy V₁.1 (opLift O₁) (tySubst σ (tySubst τ (.mk i (.op nm p args)))) =
        semTy V₂.1 (opLift O₂) (tySubst τ (.mk i (.op nm p args))) := by
      generalize hts : tySubstList τ args = ts at hlist
      simp only [tySubst, hts]
      match p, ts, hlist with
      | .undef, [], _ =>
        simp only [tySubstList, semTy]
        by_cases hb : nm.comps = ["bool"]
        · simp [hb]
        · simp [hb, opLift_congr hO hn .undef []]
      | .undef, [a], hl =>
        simp only [tySubstList, semTyList, List.cons.injEq] at hl
        simp only [tySubstList, semTy, hl.1, opLift_congr hO hn .undef _]
      | .undef, [a, b], hl =>
        simp only [tySubstList, semTyList, List.cons.injEq] at hl
        simp only [tySubstList, semTy, hl.1, hl.2.1]
        by_cases ha' : nm.comps = ["->"]
        · simp [ha']
        · simp [ha', opLift_congr hO hn .undef _]
      | .undef, a :: b :: c :: rest, hl =>
        simp only [tySubstList, semTyList, List.cons.injEq] at hl
        simp only [tySubstList, semTy, hl.1, hl.2.1, hl.2.2.1, hl.2.2.2,
          opLift_congr hO hn .undef _]
      | .def q ws, as, hl =>
        simp only [semTy, hl, opLift_congr hO hn (.def q ws) _]
    simp only [tySubst, TyAll]
    exact ⟨hself, sub⟩

theorem tyAllList_of_inst {V₁ V₂ : NeVar} {O₁ O₂ : OTName → List Type → Type}
    {bad : OTName → Prop} (hO : ∀ n As, ¬ bad n → O₁ n As = O₂ n As)
    {σ τ : String → HolType} :
    (args : List HolType) → TyNoOpList bad args →
    tyVarsAllList (fun v => TyAll (fun W => semTy V₁.1 (opLift O₁) (tySubst σ W) =
      semTy V₂.1 (opLift O₂) W) (τ v)) args →
    ∀ a, a ∈ tySubstList τ args →
      TyAll (fun W => semTy V₁.1 (opLift O₁) (tySubst σ W) = semTy V₂.1 (opLift O₂) W) a
  | [], _, _, _, h => by cases h
  | x :: xs, ha, hv, a, hmem => by
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact tyAll_of_inst hO x ha.1 hv.1
    · exact tyAllList_of_inst hO xs ha.2 hv.2 a hmem
end

/-- `TyAll` propagates through well-typed terms. -/
theorem wt_tyAll_gen {P : HolType → Prop}
    (harr : ∀ i a b, P a → P b → P (arrowAt i a b)) :
    {Γ : List HolType} → {t : Term} → {ty : HolType} → Wt Γ t ty →
    leafAll (fun _ _ ty => TyAll P ty) (fun _ ty => TyAll P ty) (TyAll P) t →
    (∀ x, x ∈ Γ → TyAll P x) → TyAll P ty
  | _, _, _, .bvar _ _ _ _ h, _, hΓ => hΓ _ (List.mem_of_getElem? h)
  | _, _, _, .fvar _ _ _ _, hl, _ => hl
  | _, _, _, .const _ _ _ _ _, hl, _ => hl
  | _, _, _, .app _ _ _ dom cod iArr _ wf _, hl, hΓ => by
    have h1 := wt_tyAll_gen harr wf hl.1 hΓ
    simp only [TyAll, arrowAt] at h1
    exact h1.2 cod (by simp)
  | _, _, _, .abs _ _ bty cod iArr _ wb, hl, hΓ => by
    have hcod := wt_tyAll_gen harr wb hl.2 (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hl.1
      · exact hΓ x hx)
    simp only [arrowAt, TyAll]
    refine ⟨harr iArr bty cod (tyAll_self _ hl.1) (tyAll_self _ hcod), fun a ha => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact hl.1
    · exact hcod

/-- Coherence of `linkInterp D` under type substitution `σ` and operator tables `O₁, O₂`
agreeing off `laterT`: proved by clean structural induction on the DAG `D`. -/
theorem linkInterp_coh {laterC laterT : List OTName} {D : List LinkDef}
    (hwf : LinkDAGWF laterC laterT D)
    (V₁ V₂ : NeVar)
    (O₁ O₂ : OTName → List Type → Type)
    (hO₁ : ∀ n As, Nonempty (O₁ n As)) (hO₂ : ∀ n As, Nonempty (O₂ n As))
    (hOeq : ∀ m As, m ∉ laterT → O₁ m As = O₂ m As)
    (σ : String → HolType)
    (n : OTName) (T : HolType)
    (hinst : InstSig (sigOf D) n T)
    (hall : TyAll (fun U => semTy V₁.1 (opLift O₁) (tySubst σ U) = semTy V₂.1 (opLift O₂) U) T) :
    HEq ((linkInterp D).const V₁ O₁ hO₁ n (tySubst σ T))
      ((linkInterp D).const V₂ O₂ hO₂ n T) := by
  induction D generalizing laterC laterT V₁ V₂ O₁ O₂ σ n T with
  | nil =>
    simp only [linkInterp, baseLinkInterp]
    have h1 := cast_heq (semTy_forgetTy V₁.1 O₁ (tySubst σ T))
      (holConst V₁ (opLift O₁) (opLift_ne hO₁) n (forgetTy (tySubst σ T)))
    have h2 := cast_heq (semTy_forgetTy V₂.1 O₂ T)
      (holConst V₂ (opLift O₂) (opLift_ne hO₂) n (forgetTy T))
    have hinst' : InstE n .undef (forgetTy T) := hinst
    have hmid : HEq (holConst V₁ (opLift O₁) (opLift_ne hO₁) n (forgetTy (tySubst σ T)))
        (holConst V₂ (opLift O₂) (opLift_ne hO₂) n (forgetTy T)) := by
      rw [forgetTy_tySubst]
      exact holBase.coh V₁ V₂ (opLift O₁) (opLift O₂) (opLift_ne hO₁) (opLift_ne hO₂)
        (fun v => forgetTy (σ v)) n (forgetTy T) hinst'
        (tyAll_forgetTy_of_tyAll V₁ V₂ O₁ O₂ σ T hall)
    exact h1.trans (hmid.trans h2.symm)
  | cons d rest ih =>
    cases d with
    | cdef c rhs =>
      obtain ⟨hcL, hceq, hfr, hcd, hnc, hno, hnoT, hinstR, hrest⟩ := hwf
      rw [linkInterp_cdef hceq]
      simp only [extConstInterp]
      by_cases hnc' : n = c
      · subst hnc'
        rw [ite_eq_left rfl, ite_eq_left rfl]
        have hc1 := cast_heq (semTy_forgetTy V₁.1 O₁ (tySubst σ T))
          (cdefVal (linkInterp rest) V₁ O₁ hO₁ rhs (forgetTy (tySubst σ T)))
        have hc2 := cast_heq (semTy_forgetTy V₂.1 O₂ T)
          (cdefVal (linkInterp rest) V₂ O₂ hO₂ rhs (forgetTy T))
        refine hc1.trans (HEq.trans ?_ hc2.symm)
        obtain ⟨hcl, ⟨wr⟩, hcov⟩ := hcd
        simp only [InstSig, sigOf, ite_eq_left rfl] at hinst
        obtain ⟨τ, hτ⟩ := hinst
        let σ' : String → HolType := fun v => forgetTy (σ v)
        have hτσ : forgetTy (tySubst σ T) = tySubst (tyComp τ σ') rhs.typeOf := by
          rw [forgetTy_tySubst, ← hτ, tySubst_comp]
        rw [hτσ, ← hτ]
        have ds₁ := cdefVal_spec (linkInterp rest) V₁ O₁ hO₁ wr hcov (tyComp τ σ')
        have ds₂ := cdefVal_spec (linkInterp rest) V₂ O₂ hO₂ wr hcov τ
        have hallF := tyAll_forgetTy_of_tyAll V₁ V₂ O₁ O₂ σ T hall
        rw [← hτ] at hallF
        have hvars := tyAll_vars_of_inst rhs.typeOf hallF
        have hTyIn := hcov _ hvars
        have hleafAll : leafAll
            (fun n _ ty => InstSig (sigOf rest) n ty ∧
              TyAll (fun U => semTy V₁.1 (opLift O₁) (tySubst σ' U) = semTy V₂.1 (opLift O₂) U) ty)
            (fun _ ty => TyAll (fun U => semTy V₁.1 (opLift O₁) (tySubst σ' U) = semTy V₂.1 (opLift O₂) U) ty)
            (TyAll (fun U => semTy V₁.1 (opLift O₁) (tySubst σ' U) = semTy V₂.1 (opLift O₂) U))
            (tmTySubst τ rhs) := by
          have ha := leafAll_tmTySubst τ rhs (leafAll_and rhs (leafAll_and rhs hno hTyIn) hinstR)
          refine leafAll_mono ?_ ?_ ?_ _ ha
          · intro nm p ty ⟨U, hU, ⟨hnoU, hvU⟩, hiU⟩
            subst hU
            exact ⟨instSig_inst hiU τ, tyAll_of_inst hOeq U hnoU hvU⟩
          · intro nm ty ⟨U, hU, ⟨hnoU, hvU⟩, _⟩
            subst hU
            exact tyAll_of_inst hOeq U hnoU hvU
          · intro ty ⟨U, hU, ⟨hnoU, hvU⟩, _⟩
            subst hU
            exact tyAll_of_inst hOeq U hnoU hvU
        have hden : HEq (denote ((linkInterp rest).toModelAt V₁ O₁ hO₁) (Γ := []) () (instWtR σ' (instWtR τ wr)))
            (denote ((linkInterp rest).toModelAt V₂ O₂ hO₂) (Γ := []) () (instWtR τ wr)) := by
          have go : {Γ : List HolType} → {t : Term} → {ty : HolType} → (w : Wt Γ t ty) →
              leafAll
                (fun n _ ty => InstSig (sigOf rest) n ty ∧
                  TyAll (fun U => semTy V₁.1 (opLift O₁) (tySubst σ' U) = semTy V₂.1 (opLift O₂) U) ty)
                (fun _ ty => TyAll (fun U => semTy V₁.1 (opLift O₁) (tySubst σ' U) = semTy V₂.1 (opLift O₂) U) ty)
                (TyAll (fun U => semTy V₁.1 (opLift O₁) (tySubst σ' U) = semTy V₂.1 (opLift O₂) U)) t →
              (∀ x, x ∈ Γ → TyAll (fun U => semTy V₁.1 (opLift O₁) (tySubst σ' U) = semTy V₂.1 (opLift O₂) U) x) →
              (ρ₁ : Env V₁.1 (opLift O₁) (Γ.map (tySubst σ'))) → (ρ₂ : Env V₂.1 (opLift O₂) Γ) →
              EnvL V₁ V₂ O₁ O₂ σ' Γ ρ₁ ρ₂ →
              HEq (denote ((linkInterp rest).toModelAt V₁ O₁ hO₁) ρ₁ (instWtR σ' w))
                (denote ((linkInterp rest).toModelAt V₂ O₂ hO₂) ρ₂ w) := by
            intro Γ t ty w
            induction w with
            | bvar Γ i ty id h =>
              intro _ _ ρ₁ ρ₂ hρ
              simp only [instWtR, denote]
              exact envGet_L Γ ρ₁ ρ₂ hρ i ty h _
            | fvar Γ n ty id =>
              intro hl _ _ _ _
              simp only [instWtR, denote, LinkInterp.toModelAt]
              exact heq_choice (tyAll_self ty hl) _ _
            | const Γ n p ty id =>
              intro hl _ _ _ _
              simp only [instWtR, denote, LinkInterp.toModelAt]
              exact ih hrest V₁ V₂ O₁ O₂ hO₁ hO₂ hOeq σ' n ty hl.1 hl.2
            | app Γ f a dom cod iArr id wf wa ihf iha =>
              intro hl hΓ ρ₁ ρ₂ hρ
              have hfa := wt_tyAll_gen (fun i a b ha hb => by
                simp only [tySubst_arrow, semTy_arrow, ha, hb]) wf
                (leafAll_mono (fun _ _ _ h => h.2) (fun _ _ h => h) (fun _ h => h) f hl.1) hΓ
              simp only [arrowAt, TyAll] at hfa
              have hdom := tyAll_self dom (hfa.2 dom (by simp))
              have hcod := tyAll_self cod (hfa.2 cod (by simp))
              simp only [instWtR, denote]
              exact heq_app hdom hcod (ihf hl.1 hΓ ρ₁ ρ₂ hρ) (iha hl.2 hΓ ρ₁ ρ₂ hρ)
            | abs Γ body bty cod iArr id wb ihb =>
              intro hl hΓ ρ₁ ρ₂ hρ
              have hΓ' : ∀ x, x ∈ bty :: Γ →
                  TyAll (fun U => semTy V₁.1 (opLift O₁) (tySubst σ' U) = semTy V₂.1 (opLift O₂) U) x :=
                fun x hx => by rcases List.mem_cons.mp hx with rfl | hx; exact hl.1; exact hΓ x hx
              have hcod := wt_tyAll_gen (fun i a b ha hb => by
                simp only [tySubst_arrow, semTy_arrow, ha, hb]) wb
                (leafAll_mono (fun _ _ _ h => h.2) (fun _ _ h => h) (fun _ h => h) body hl.2) hΓ'
              simp only [instWtR, denote]
              exact heq_fun (tyAll_self bty hl.1) (tyAll_self cod hcod) fun v v' hv =>
                ihb hl.2 hΓ' (envWith _ v ρ₁) (envWith _ v' ρ₂) ⟨hv, hρ⟩
          exact go (instWtR τ wr) hleafAll (fun _ h => by cases h) () () trivial
        have mid := denote_heq_of_eq ((linkInterp rest).toModelAt V₁ O₁ hO₁)
          (tmTySubst_comp τ σ' rhs) (tySubst_comp τ σ' _)
          (instWtR σ' (instWtR τ wr)) (instWtR (tyComp τ σ') wr) ()
        exact ds₁.trans (mid.symm.trans (hden.trans ds₂.symm))
      · rw [ite_eq_right hnc', ite_eq_right hnc']
        have hinst' : InstSig (sigOf rest) n T := by
          unfold InstSig at hinst ⊢
          simp only [sigOf, ite_eq_right hnc'] at hinst
          exact hinst
        exact ih hrest V₁ V₂ O₁ O₂ hO₁ hO₂ hOeq σ n T hinst' hall
    | tdef tn a r vs pred =>
      obtain ⟨htnL, htnb, htna, haL, hrL, har, hae, hre, hfp, htd, hnc, hno, hnoR,
        hinstP, hrest⟩ := hwf
      rw [linkInterp_tdef hae hre]
      simp only [extTypeInterp]
      have hOeq' : ∀ m As, m ∉ tn :: laterT → O₁ m As = O₂ m As := fun m As hm =>
        hOeq m As (fun hl => hm (List.mem_cons_of_mem _ hl))
      by_cases hna : n = a
      · subst hna
        rw [ite_eq_left rfl, ite_eq_left rfl]
        simp only [InstSig, sigOf, ite_eq_left rfl] at hinst
        obtain ⟨τ, hτ⟩ := hinst
        let σ' : String → HolType := fun v => forgetTy (σ v)
        have hcar := tyAll_self T hall
        have hallF := tyAll_forgetTy_of_tyAll V₁ V₂ O₁ O₂ σ T hall
        rw [← hτ] at hallF
        have hvars : ∀ v, v ∈ vs →
            semTy V₁.1 (opLift O₁) (tySubst σ' (τ v)) = semTy V₂.1 (opLift O₂) (τ v) := by
          have h1 := tyAll_vars_of_inst
            (arrowAt 0 (firstArg pred.typeOf) (.mk 0 (.op tn .undef (tvars vs)))) hallF
          simp only [arrowAt, tyVarsAll, tyVarsAllList] at h1
          have h2 := tyVarsAllList_tvars _ vs h1.2.1
          intro v hv
          exact tyAll_self (τ v) (h2 v hv)
        have ha₁ : absArgs (forgetTy (tySubst σ T)) = some (tySubstList (tyComp τ σ') (tvars vs)) := by
          have hc : forgetTy (tySubst σ T) = tySubst (tyComp τ σ')
              (arrowAt 0 (firstArg pred.typeOf) (.mk 0 (.op tn .undef (tvars vs)))) := by
            rw [forgetTy_tySubst, ← hτ, tySubst_comp]
          rw [hc]
          simp [absArgs, tySubst, tySubstList, arrowAt, HolType.kind]
        have ha₂ : absArgs (forgetTy T) = some (tySubstList τ (tvars vs)) := by
          rw [← hτ]
          simp [absArgs, tySubst, tySubstList, arrowAt, HolType.kind]
        have hAs : semTyList V₁.1 (opLift O₁) (tySubstList (tyComp τ σ') (tvars vs)) =
            semTyList V₂.1 (opLift O₂) (tySubstList τ (tvars vs)) := by
          rw [semTyList_inst_tvars, semTyList_inst_tvars]
          exact List.map_congr_left fun v hv => hvars v hv
        unfold linkAbsVal
        rw [ha₁, ha₂]
        exact dite_map_heq (by rw [hAs]) hcar (fun d => d.R → carOf d) absMap _ _
          (heq_choice hcar _ _)
      · rw [ite_eq_right hna, ite_eq_right hna]
        by_cases hnr : n = r
        · subst hnr
          rw [ite_eq_left rfl, ite_eq_left rfl]
          simp only [InstSig, sigOf, ite_eq_right hna, ite_eq_left rfl] at hinst
          obtain ⟨τ, hτ⟩ := hinst
          let σ' : String → HolType := fun v => forgetTy (σ v)
          have hcar := tyAll_self T hall
          have hallF := tyAll_forgetTy_of_tyAll V₁ V₂ O₁ O₂ σ T hall
          rw [← hτ] at hallF
          have hvars : ∀ v, v ∈ vs →
              semTy V₁.1 (opLift O₁) (tySubst σ' (τ v)) = semTy V₂.1 (opLift O₂) (τ v) := by
            have h1 := tyAll_vars_of_inst
              (arrowAt 0 (.mk 0 (.op tn .undef (tvars vs))) (firstArg pred.typeOf)) hallF
            simp only [arrowAt, tyVarsAll, tyVarsAllList] at h1
            have h2 := tyVarsAllList_tvars _ vs h1.1
            intro v hv
            exact tyAll_self (τ v) (h2 v hv)
          have hr₁ : repArgs (forgetTy (tySubst σ T)) = some (tySubstList (tyComp τ σ') (tvars vs)) := by
            have hc : forgetTy (tySubst σ T) = tySubst (tyComp τ σ')
                (arrowAt 0 (.mk 0 (.op tn .undef (tvars vs))) (firstArg pred.typeOf)) := by
              rw [forgetTy_tySubst, ← hτ, tySubst_comp]
            rw [hc]
            simp [repArgs, tySubst, tySubstList, arrowAt, HolType.kind]
          have hr₂ : repArgs (forgetTy T) = some (tySubstList τ (tvars vs)) := by
            rw [← hτ]
            simp [repArgs, tySubst, tySubstList, arrowAt, HolType.kind]
          have hAs : semTyList V₁.1 (opLift O₁) (tySubstList (tyComp τ σ') (tvars vs)) =
              semTyList V₂.1 (opLift O₂) (tySubstList τ (tvars vs)) := by
            rw [semTyList_inst_tvars, semTyList_inst_tvars]
            exact List.map_congr_left fun v hv => hvars v hv
          unfold linkRepVal
          rw [hr₁, hr₂]
          exact dite_map_heq (by rw [hAs]) hcar (fun d => carOf d → d.R) repMap _ _
            (heq_choice hcar _ _)
        · rw [ite_eq_right hnr, ite_eq_right hnr]
          have hinst' : InstSig (sigOf rest) n T := by
            unfold InstSig at hinst ⊢
            simp only [sigOf, ite_eq_right hna, ite_eq_right hnr] at hinst
            exact hinst
          exact ih hrest V₁ V₂ O₁ O₂ hO₁ hO₂ hOeq' σ n T hinst' hall

/-- Term-level coherence between `(linkInterp D).toModelAt V₁ O₁` and `(linkInterp D).toModelAt V₂ O₂`. -/
theorem linkInterp_denote_coh {laterC laterT : List OTName} {D : List LinkDef}
    (hwf : LinkDAGWF laterC laterT D)
    (V₁ V₂ : NeVar)
    (O₁ O₂ : OTName → List Type → Type)
    (hO₁ : ∀ n As, Nonempty (O₁ n As)) (hO₂ : ∀ n As, Nonempty (O₂ n As))
    (hOeq : ∀ m As, m ∉ laterT → O₁ m As = O₂ m As)
    (σ : String → HolType) {X : String → Prop}
    (hX : ∀ v, X v → semTy V₁.1 (opLift O₁) (σ v) = V₂.1 v)
    {t : Term} {ty : HolType} (w : Wt [] t ty)
    (hno : TmNoOp (fun m => m ∈ laterT) t)
    (hXv : TyIn X t) (hinst : InstSigTm (sigOf D) t) :
    HEq (denote ((linkInterp D).toModelAt V₁ O₁ hO₁) (Γ := []) () (instWtR σ w))
      (denote ((linkInterp D).toModelAt V₂ O₂ hO₂) (Γ := []) () w) := by
  have hall := leafAll_and t (leafAll_and t hno hXv) hinst
  have go : {Γ : List HolType} → {u : Term} → {τ : HolType} → (wu : Wt Γ u τ) →
      leafAll (fun n _ U => (TyNoOp (fun m => m ∈ laterT) U ∧ tyVarsAll X U) ∧ InstSig (sigOf D) n U)
        (fun _ U => (TyNoOp (fun m => m ∈ laterT) U ∧ tyVarsAll X U) ∧ True)
        (fun U => (TyNoOp (fun m => m ∈ laterT) U ∧ tyVarsAll X U) ∧ True) u →
      (∀ x, x ∈ Γ → TyAll (fun U => semTy V₁.1 (opLift O₁) (tySubst σ U) = semTy V₂.1 (opLift O₂) U) x) →
      (ρ₁ : Env V₁.1 (opLift O₁) (Γ.map (tySubst σ))) → (ρ₂ : Env V₂.1 (opLift O₂) Γ) →
      EnvL V₁ V₂ O₁ O₂ σ Γ ρ₁ ρ₂ →
      HEq (denote ((linkInterp D).toModelAt V₁ O₁ hO₁) ρ₁ (instWtR σ wu))
        (denote ((linkInterp D).toModelAt V₂ O₂ hO₂) ρ₂ wu) := by
    intro Γ u τ wu
    induction wu with
    | bvar Γ i ty id h =>
      intro _ _ ρ₁ ρ₂ hρ
      simp only [instWtR, denote]
      exact envGet_L Γ ρ₁ ρ₂ hρ i ty h _
    | fvar Γ n ty id =>
      intro hl _ _ _ _
      simp only [instWtR, denote, LinkInterp.toModelAt]
      exact heq_choice (carrier_coh_L V₁ V₂ O₁ O₂ hOeq σ hX ty hl.1.2 hl.1.1) _ _
    | const Γ n p ty id =>
      intro hl _ _ _ _
      simp only [instWtR, denote, LinkInterp.toModelAt]
      exact linkInterp_coh hwf V₁ V₂ O₁ O₂ hO₁ hO₂ hOeq σ n ty hl.2
        (tyAll_carrier_coh_L V₁ V₂ O₁ O₂ hOeq σ hX ty hl.1.2 hl.1.1)
    | app Γ f a dom cod iArr id wf wa ihf iha =>
      intro hl hΓ ρ₁ ρ₂ hρ
      have hfa := wt_tyAll_gen (fun i a b ha hb => by
        simp only [tySubst_arrow, semTy_arrow, ha, hb]) wf
        (leafAll_mono (fun _ _ U h => tyAll_carrier_coh_L V₁ V₂ O₁ O₂ hOeq σ hX U h.1.2 h.1.1)
          (fun _ U h => tyAll_carrier_coh_L V₁ V₂ O₁ O₂ hOeq σ hX U h.1.2 h.1.1)
          (fun U h => tyAll_carrier_coh_L V₁ V₂ O₁ O₂ hOeq σ hX U h.1.2 h.1.1) f hl.1) hΓ
      simp only [arrowAt, TyAll] at hfa
      have hdom := tyAll_self dom (hfa.2 dom (by simp))
      have hcod := tyAll_self cod (hfa.2 cod (by simp))
      simp only [instWtR, denote]
      exact heq_app hdom hcod (ihf hl.1 hΓ ρ₁ ρ₂ hρ) (iha hl.2 hΓ ρ₁ ρ₂ hρ)
    | abs Γ body bty cod iArr id wb ihb =>
      intro hl hΓ ρ₁ ρ₂ hρ
      have hbty := tyAll_carrier_coh_L V₁ V₂ O₁ O₂ hOeq σ hX bty hl.1.1.2 hl.1.1.1
      have hΓ' : ∀ x, x ∈ bty :: Γ →
          TyAll (fun U => semTy V₁.1 (opLift O₁) (tySubst σ U) = semTy V₂.1 (opLift O₂) U) x :=
        fun x hx => by rcases List.mem_cons.mp hx with rfl | hx; exact hbty; exact hΓ x hx
      have hcod := wt_tyAll_gen (fun i a b ha hb => by
        simp only [tySubst_arrow, semTy_arrow, ha, hb]) wb
        (leafAll_mono (fun _ _ U h => tyAll_carrier_coh_L V₁ V₂ O₁ O₂ hOeq σ hX U h.1.2 h.1.1)
          (fun _ U h => tyAll_carrier_coh_L V₁ V₂ O₁ O₂ hOeq σ hX U h.1.2 h.1.1)
          (fun U h => tyAll_carrier_coh_L V₁ V₂ O₁ O₂ hOeq σ hX U h.1.2 h.1.1) body hl.2) hΓ'
      simp only [instWtR, denote]
      exact heq_fun (tyAll_self bty hbty) (tyAll_self cod hcod) fun v v' hv =>
        ihb hl.2 hΓ' (envWith _ v ρ₁) (envWith _ v' ρ₂) ⟨hv, hρ⟩
  exact go w hall (fun _ h => by cases h) () () trivial

/-! ## `StdBase` and `bool_defs` in `linkModel D V` -/

theorem linkInterp_const_not_mem {laterC laterT : List OTName} {D : List LinkDef}
    (hwf : LinkDAGWF laterC laterT D) (V : NeVar)
    (O : OTName → List Type → Type) (hO : ∀ n As, Nonempty (O n As))
    {n : OTName} (hn : n ∉ definedConsts D) (T : HolType) :
    (linkInterp D).const V O hO n T = baseLinkInterp.const V O hO n T := by
  induction D generalizing laterC laterT with
  | nil => rfl
  | cons d rest ih =>
    cases d with
    | cdef c rhs =>
      obtain ⟨_, hceq, _, _, _, _, _, _, hrest⟩ := hwf
      simp only [definedConsts, List.mem_cons, not_or] at hn
      rw [linkInterp_cdef hceq]
      simp only [extConstInterp, ite_eq_right hn.1]
      exact ih hrest hn.2
    | tdef tn a r vs pred =>
      obtain ⟨_, _, _, _, _, _, hae, hre, _, _, _, _, _, _, hrest⟩ := hwf
      simp only [definedConsts, List.mem_cons, not_or] at hn
      rw [linkInterp_tdef hae hre]
      simp only [extTypeInterp, ite_eq_right hn.1, ite_eq_right hn.2.1]
      exact ih hrest hn.2.2

/-- Every well-formed DAG model that does not redefine base constants reads all HOL base
constants standardly. -/
theorem stdBase_linkModel {D : List LinkDef} (hwf : LinkDAGWF [] [] D) (hnb : NoBaseRedef D)
    (V : NeVar) : StdBase (linkModel D V) := by
  let O := (linkInterp D).op
  let hO := (linkInterp D).opNe
  have hbase : ∀ {n : OTName} (hn : n ∈ baseNames) (T : HolType),
      (linkModel D V).const n .undef T =
        cast (semTy_forgetTy V.1 O T) (holConst V (opLift O) (opLift_ne hO) n (forgetTy T)) := by
    intro n hn T
    have hnot : n ∉ definedConsts D := fun hm => hnb n hm hn
    exact linkInterp_const_not_mem hwf V O hO hnot T
  have val : ∀ {n : OTName} (hn : n ∈ baseNames) {T : HolType} {v : semTy V.1 (opLift O) T},
      forgetTy T = T →
      holAt? V.1 (opLift O) (semTy_nonempty V.1 (opLift O) V.2 (opLift_ne hO)) n T = some v →
      HEq ((linkModel D V).const n .undef T) v := by
    intro n hn T v hf ha
    rw [hbase hn T]
    refine (cast_heq _ _).trans ?_
    rw [hf]
    exact heq_of_eq (holConst_val V (opLift O) (opLift_ne hO) ha)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun α => ?_, fun α => ?_, fun α => ?_⟩
  · exact val (by simp [baseNames]) (v := show semTy V.1 (opLift O) (boolAt 0) from True) rfl
      (by rw [holAt?_T]; exact c0At?_std _ _ _ 0)
  · exact val (by simp [baseNames]) (v := show semTy V.1 (opLift O) (boolAt 0) from False) rfl
      (by rw [holAt?_F]; exact c0At?_std _ _ _ 0)
  · exact val (by simp [baseNames])
      (v := show semTy V.1 (opLift O) (arrowAt 0 (boolAt 0) (boolAt 0)) from Not) rfl
      (by rw [holAt?_not]; exact c1At?_std _ _ _ 0 0 0)
  · exact val (by simp [baseNames])
      (v := show semTy V.1 (opLift O) (arrowAt 0 (boolAt 0) (arrowAt 0 (boolAt 0) (boolAt 0))) from And) rfl
      (by rw [holAt?_and]; exact c2At?_std _ _ _ 0 0 0 0 0)
  · exact val (by simp [baseNames])
      (v := show semTy V.1 (opLift O) (arrowAt 0 (boolAt 0) (arrowAt 0 (boolAt 0) (boolAt 0))) from Or) rfl
      (by rw [holAt?_or]; exact c2At?_std _ _ _ 0 0 0 0 0)
  · exact val (by simp [baseNames])
      (v := show semTy V.1 (opLift O) (arrowAt 0 (boolAt 0) (arrowAt 0 (boolAt 0) (boolAt 0))) from
        fun a b : Prop => a → b) rfl
      (by rw [holAt?_imp]; exact c2At?_std _ _ _ 0 0 0 0 0)
  · rw [hbase (by simp [baseNames])]
    refine (cast_heq _ _).trans ?_
    show HEq (holConst V (opLift O) (opLift_ne hO) allName
        (arrowAt 0 (arrowAt 0 (forgetTy α) (boolAt 0)) (boolAt 0)))
      (fun P : semTy V.1 (opLift O) α → Prop => ∀ x, P x)
    rw [holConst_val V (opLift O) (opLift_ne hO)
      (v := show semTy V.1 (opLift O) (arrowAt 0 (arrowAt 0 (forgetTy α) (boolAt 0)) (boolAt 0)) from
        fun P => ∀ x, P x)
      (by rw [holAt?_all]; exact cqAt?_std _ _ (fun A P => ∀ x : A, P x) _ 0 0 0 0)]
    exact heq_q' (fun A P => ∀ x : A, P x) (semTy_forgetTy V.1 O α)
  · rw [hbase (by simp [baseNames])]
    refine (cast_heq _ _).trans ?_
    show HEq (holConst V (opLift O) (opLift_ne hO) exName
        (arrowAt 0 (arrowAt 0 (forgetTy α) (boolAt 0)) (boolAt 0)))
      (fun P : semTy V.1 (opLift O) α → Prop => ∃ x, P x)
    rw [holConst_val V (opLift O) (opLift_ne hO)
      (v := show semTy V.1 (opLift O) (arrowAt 0 (arrowAt 0 (forgetTy α) (boolAt 0)) (boolAt 0)) from
        fun P => ∃ x, P x)
      (by rw [holAt?_ex]; exact cqAt?_std _ _ (fun A P => ∃ x : A, P x) _ 0 0 0 0)]
    exact heq_q' (fun A P => ∃ x : A, P x) (semTy_forgetTy V.1 O α)
  · refine ⟨semTy_nonempty V.1 (opLift O) V.2 (opLift_ne hO) α, ?_⟩
    rw [hbase (by simp [baseNames])]
    refine (cast_heq _ _).trans ?_
    show HEq (holConst V (opLift O) (opLift_ne hO) selName
        (arrowAt 0 (arrowAt 0 (forgetTy α) (boolAt 0)) (forgetTy α)))
      (fun P => @Classical.epsilon _ (semTy_nonempty V.1 (opLift O) V.2 (opLift_ne hO) α) P)
    rw [holConst_val V (opLift O) (opLift_ne hO)
      (v := show semTy V.1 (opLift O) (arrowAt 0 (arrowAt 0 (forgetTy α) (boolAt 0)) (forgetTy α)) from
        fun P => @Classical.epsilon _ (semTy_nonempty V.1 (opLift O) V.2 (opLift_ne hO) (forgetTy α)) P)
      (by rw [holAt?_sel]; exact selAt?_std _ _ _ _ 0 0 0)]
    exact heq_eps (semTy_forgetTy V.1 O α) _ _

/-- Every axiom of `bool_defs.ot.art` holds in `linkModel D V` at every type instance and
valuation, provided `D` does not redefine base constants. -/
theorem boolDefs_sat_linkModel {D : List LinkDef} (hwf : LinkDAGWF [] [] D) (hnb : NoBaseRedef D)
    (V : NeVar) : Sat (BoolDefs.axioms.map fun b => ([], b)) (linkModel D V) := by
  refine sat_of_instances (fun q hq => ?_) (fun q hq => ?_) (fun q hq σ => ?_)
  all_goals obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hq
  · obtain ⟨w, _⟩ := boolDefs_holds (stdBase_linkModel hwf hnb V) b hb
    exact ⟨rfl, boolDefs_closed b hb, ⟨w⟩⟩
  · obtain ⟨w, hw⟩ := boolDefs_holds (stdBase_linkModel hwf hnb V) b hb
    exact ⟨w, hw⟩
  · obtain ⟨w, hw⟩ := boolDefs_holds ((stdBase_linkModel hwf hnb V).reindex σ) b hb
    exact (holds_instTy _ σ w).mpr ⟨w, hw⟩

/-! ## Splitting a well-formed DAG at any `cdef` or `tdef` -/

theorem linkAbsVal_congr {td₁ td₂ : OTName → List Type → TDData} {tn : OTName}
    (h : ∀ As, td₁ tn As = td₂ tn As) (V : NeVar) (O : OTName → List Type → Type)
    (hO : ∀ n As, Nonempty (O n As)) (T : HolType) :
    linkAbsVal td₁ V O hO tn T = linkAbsVal td₂ V O hO tn T := by
  unfold linkAbsVal
  cases absArgs (forgetTy T) with
  | none => rfl
  | some args =>
    exact eq_of_heq (dite_map_heq (h _) rfl (fun d => d.R → carOf d) absMap _ _ HEq.rfl)

theorem linkRepVal_congr {td₁ td₂ : OTName → List Type → TDData} {tn : OTName}
    (h : ∀ As, td₁ tn As = td₂ tn As) (V : NeVar) (O : OTName → List Type → Type)
    (hO : ∀ n As, Nonempty (O n As)) (T : HolType) :
    linkRepVal td₁ V O hO tn T = linkRepVal td₂ V O hO tn T := by
  unfold linkRepVal
  cases repArgs (forgetTy T) with
  | none => rfl
  | some args =>
    exact eq_of_heq (dite_map_heq (h _) rfl (fun d => carOf d → d.R) repMap _ _ HEq.rfl)

theorem linkAbsVal_apply {td : OTName → List Type → TDData} {tn : OTName}
    (V : NeVar) (O : OTName → List Type → Type) (hO : ∀ n As, Nonempty (O n As))
    {T : HolType} {args : List HolType} {As : List Type}
    (ha : absArgs (forgetTy T) = some args)
    (hAs : semTyList V.1 (opLift O) args = As)
    (hc : semTy V.1 (opLift O) T = ((td tn As).R → carOf (td tn As))) :
    linkAbsVal td V O hO tn T = cast hc.symm (absMap (td tn As)) := by
  unfold linkAbsVal
  rw [ha]
  dsimp only
  subst hAs
  exact dite_eq_left hc

theorem linkRepVal_apply {td : OTName → List Type → TDData} {tn : OTName}
    (V : NeVar) (O : OTName → List Type → Type) (hO : ∀ n As, Nonempty (O n As))
    {T : HolType} {args : List HolType} {As : List Type}
    (hr : repArgs (forgetTy T) = some args)
    (hAs : semTyList V.1 (opLift O) args = As)
    (hc : semTy V.1 (opLift O) T = (carOf (td tn As) → (td tn As).R)) :
    linkRepVal td V O hO tn T = cast hc.symm (repMap (td tn As)) := by
  unfold linkRepVal
  rw [hr]
  dsimp only
  subst hAs
  exact dite_eq_left hc

theorem linkInterp_split_cdef {laterC laterT : List OTName} {D : List LinkDef}
    (hwf : LinkDAGWF laterC laterT D) {c : OTName} {F : Term} (hm : LinkDef.cdef c F ∈ D) :
    ∃ (suf : List LinkDef) (lC lT : List OTName),
      (∀ x, x ∈ laterC → x ∈ lC) ∧ (∀ x, x ∈ laterT → x ∈ lT) ∧
      LinkDAGWF lC lT (LinkDef.cdef c F :: suf) ∧
      (∀ V O hO T, (linkInterp D).const V O hO c T =
        (linkInterp (LinkDef.cdef c F :: suf)).const V O hO c T) ∧
      (∀ V O hO {u : Term} {ty : HolType} (w : Wt [] u ty),
        TmNoConst (fun m => m = c ∨ m ∈ lC) u →
        denote ((linkInterp D).toModelAt V O hO) (Γ := []) () w =
          denote ((linkInterp suf).toModelAt V O hO) (Γ := []) () w) := by
  induction D generalizing laterC laterT with
  | nil => cases hm
  | cons d rest ih =>
    rcases List.mem_cons.mp hm with rfl | hm'
    · have hwf₀ := hwf
      obtain ⟨_, hceq, _, _, _, _, _, _, _⟩ := hwf
      refine ⟨rest, laterC, laterT, fun _ h => h, fun _ h => h, hwf₀,
        fun _ _ _ _ => rfl, fun V O hO u ty w hnc => ?_⟩
      rw [linkInterp_cdef hceq]
      exact linkInterp_toModelAt_agree_cdef hceq V O hO w
        (tmNoConst_mono (fun _ h => Or.inl h) u hnc)
    · cases d with
      | cdef c' rhs' =>
        obtain ⟨_, hceq', _, _, _, _, _, _, hrest⟩ := hwf
        obtain ⟨suf, lC, lT, hsubC, hsubT, hwfS, hconst, hden⟩ := ih hrest hm'
        have hcne : c ≠ c' := fun h =>
          (linkDAGWF_not_mem_later hrest).1 c (mem_definedConsts_of_cdef hm') (h ▸ List.mem_cons_self)
        have hc'Mem : c' ∈ lC := hsubC c' List.mem_cons_self
        refine ⟨suf, lC, lT, fun x hx => hsubC x (List.mem_cons_of_mem _ hx), hsubT, hwfS, ?_, ?_⟩
        · intro V O hO T
          rw [linkInterp_cdef hceq']
          simp only [extConstInterp, ite_eq_right hcne]
          exact hconst V O hO T
        · intro V O hO u ty w hnc
          rw [linkInterp_cdef hceq']
          rw [linkInterp_toModelAt_agree_cdef hceq' V O hO w
            (tmNoConst_mono (fun _ h => Or.inr (h ▸ hc'Mem)) u hnc)]
          exact hden V O hO w hnc
      | tdef tn' a' r' vs' pred' =>
        obtain ⟨_, _, _, _, _, _, hae', hre', _, _, _, _, _, _, hrest⟩ := hwf
        obtain ⟨suf, lC, lT, hsubC, hsubT, hwfS, hconst, hden⟩ := ih hrest hm'
        have hane : c ≠ a' := fun h =>
          (linkDAGWF_not_mem_later hrest).1 c (mem_definedConsts_of_cdef hm') (h ▸ List.mem_cons_self)
        have hrne : c ≠ r' := fun h =>
          (linkDAGWF_not_mem_later hrest).1 c (mem_definedConsts_of_cdef hm')
            (h ▸ List.mem_cons_of_mem _ List.mem_cons_self)
        have ha'Mem : a' ∈ lC := hsubC a' List.mem_cons_self
        have hr'Mem : r' ∈ lC := hsubC r' (List.mem_cons_of_mem _ List.mem_cons_self)
        refine ⟨suf, lC, lT, fun x hx => hsubC x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)),
          fun x hx => hsubT x (List.mem_cons_of_mem _ hx), hwfS, ?_, ?_⟩
        · intro V O hO T
          rw [linkInterp_tdef hae' hre']
          simp only [extTypeInterp, ite_eq_right hane, ite_eq_right hrne]
          exact hconst V O hO T
        · intro V O hO u ty w hnc
          rw [linkInterp_tdef hae' hre']
          rw [linkInterp_toModelAt_agree_tdef hae' hre' V O hO w
            (tmNoConst_mono (fun m hm'' => by rcases hm'' with rfl | rfl; exact Or.inr ha'Mem; exact Or.inr hr'Mem) u hnc)]
          exact hden V O hO w hnc

theorem linkInterp_split_tdef {laterC laterT : List OTName} {D : List LinkDef}
    (hwf : LinkDAGWF laterC laterT D) {tn a r : OTName} {vs : List String} {P : Term}
    (hm : LinkDef.tdef tn a r vs P ∈ D) :
    ∃ (suf : List LinkDef) (lC lT : List OTName),
      (∀ x, x ∈ laterC → x ∈ lC) ∧ (∀ x, x ∈ laterT → x ∈ lT) ∧
      LinkDAGWF lC lT (LinkDef.tdef tn a r vs P :: suf) ∧
      (∀ As, (linkInterp D).td tn As = tdefData (linkInterp suf) vs P As) ∧
      (∀ m As, m ∉ tn :: lT → (linkInterp D).op m As = (linkInterp suf).op m As) ∧
      (∀ V O hO T, (linkInterp D).const V O hO a T = linkAbsVal (linkInterp D).td V O hO tn T) ∧
      (∀ V O hO T, (linkInterp D).const V O hO r T = linkRepVal (linkInterp D).td V O hO tn T) ∧
      (∀ V O hO {u : Term} {ty : HolType} (w : Wt [] u ty),
        TmNoConst (fun m => m = a ∨ m = r ∨ m ∈ lC) u →
        denote ((linkInterp D).toModelAt V O hO) (Γ := []) () w =
          denote ((linkInterp suf).toModelAt V O hO) (Γ := []) () w) := by
  induction D generalizing laterC laterT with
  | nil => cases hm
  | cons d rest ih =>
    rcases List.mem_cons.mp hm with rfl | hm'
    · have hwf₀ := hwf
      obtain ⟨_, _, _, _, _, har, hae, hre, _, _, _, _, _, _, _⟩ := hwf
      refine ⟨rest, laterC, laterT, fun _ h => h, fun _ h => h, hwf₀, ?_, ?_, ?_, ?_, ?_⟩
      · intro As
        rw [linkInterp_tdef hae hre]
        simp [extTypeInterp]
      · intro m As hm''
        have hmne : m ≠ tn := fun h => hm'' (h ▸ List.mem_cons_self)
        rw [linkInterp_tdef hae hre]
        simp [LinkInterp.op, extTypeInterp, ite_eq_right hmne]
      · intro V O hO T
        rw [linkInterp_tdef hae hre]
        simp [extTypeInterp]
      · intro V O hO T
        rw [linkInterp_tdef hae hre]
        simp [extTypeInterp, ite_eq_right har.symm]
      · intro V O hO u ty w hnc
        rw [linkInterp_tdef hae hre]
        exact linkInterp_toModelAt_agree_tdef hae hre V O hO w
          (tmNoConst_mono (fun _ h => by rcases h with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl)) u hnc)
    · obtain ⟨htnM, haM, hrM⟩ := mem_defined_of_tdef hm'
      cases d with
      | cdef c' rhs' =>
        obtain ⟨_, hceq', _, _, _, _, _, _, hrest⟩ := hwf
        obtain ⟨suf, lC, lT, hsubC, hsubT, hwfS, htd, hop, hca, hcr, hden⟩ := ih hrest hm'
        have hane : a ≠ c' := fun h => (linkDAGWF_not_mem_later hrest).1 a haM (h ▸ List.mem_cons_self)
        have hrne : r ≠ c' := fun h => (linkDAGWF_not_mem_later hrest).1 r hrM (h ▸ List.mem_cons_self)
        have hc'Mem : c' ∈ lC := hsubC c' List.mem_cons_self
        refine ⟨suf, lC, lT, fun x hx => hsubC x (List.mem_cons_of_mem _ hx), hsubT, hwfS,
          ?_, ?_, ?_, ?_, ?_⟩
        · intro As; rw [linkInterp_cdef hceq']; exact htd As
        · intro m As hm''; rw [linkInterp_cdef hceq']; exact hop m As hm''
        · intro V O hO T
          rw [linkInterp_cdef hceq']
          simp only [extConstInterp, ite_eq_right hane]
          exact hca V O hO T
        · intro V O hO T
          rw [linkInterp_cdef hceq']
          simp only [extConstInterp, ite_eq_right hrne]
          exact hcr V O hO T
        · intro V O hO u ty w hnc
          rw [linkInterp_cdef hceq']
          rw [linkInterp_toModelAt_agree_cdef hceq' V O hO w
            (tmNoConst_mono (fun _ h => Or.inr (Or.inr (h ▸ hc'Mem))) u hnc)]
          exact hden V O hO w hnc
      | tdef tn' a' r' vs' pred' =>
        obtain ⟨_, _, _, _, _, _, hae', hre', _, _, _, _, _, _, hrest⟩ := hwf
        obtain ⟨suf, lC, lT, hsubC, hsubT, hwfS, htd, hop, hca, hcr, hden⟩ := ih hrest hm'
        have htnne : tn ≠ tn' := fun h => (linkDAGWF_not_mem_later hrest).2 tn htnM (h ▸ List.mem_cons_self)
        have haa' : a ≠ a' := fun h => (linkDAGWF_not_mem_later hrest).1 a haM (h ▸ List.mem_cons_self)
        have har' : a ≠ r' := fun h => (linkDAGWF_not_mem_later hrest).1 a haM (h ▸ List.mem_cons_of_mem _ List.mem_cons_self)
        have hra' : r ≠ a' := fun h => (linkDAGWF_not_mem_later hrest).1 r hrM (h ▸ List.mem_cons_self)
        have hrr' : r ≠ r' := fun h => (linkDAGWF_not_mem_later hrest).1 r hrM (h ▸ List.mem_cons_of_mem _ List.mem_cons_self)
        have ha'Mem : a' ∈ lC := hsubC a' List.mem_cons_self
        have hr'Mem : r' ∈ lC := hsubC r' (List.mem_cons_of_mem _ List.mem_cons_self)
        have htn'Mem : tn' ∈ lT := hsubT tn' List.mem_cons_self
        have htdEq : (linkInterp (.tdef tn' a' r' vs' pred' :: rest)).td tn = (linkInterp rest).td tn := by
          funext As
          rw [linkInterp_tdef hae' hre']
          simp [extTypeInterp, ite_eq_right htnne]
        refine ⟨suf, lC, lT,
          fun x hx => hsubC x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)),
          fun x hx => hsubT x (List.mem_cons_of_mem _ hx), hwfS, ?_, ?_, ?_, ?_, ?_⟩
        · intro As; rw [htdEq]; exact htd As
        · intro m As hm''
          have hmne : m ≠ tn' := fun h => hm'' (List.mem_cons_of_mem _ (h ▸ htn'Mem))
          rw [linkInterp_tdef hae' hre']
          simp only [LinkInterp.op, extTypeInterp, ite_eq_right hmne]
          exact hop m As hm''
        · intro V O hO T
          rw [linkInterp_tdef hae' hre']
          simp only [extTypeInterp, ite_eq_right haa', ite_eq_right har']
          rw [hca V O hO T]
          exact linkAbsVal_congr (fun As => (ite_eq_right htnne).symm) V O hO T
        · intro V O hO T
          rw [linkInterp_tdef hae' hre']
          simp only [extTypeInterp, ite_eq_right hra', ite_eq_right hrr']
          rw [hcr V O hO T]
          exact linkRepVal_congr (fun As => (ite_eq_right htnne).symm) V O hO T
        · intro V O hO u ty w hnc
          rw [linkInterp_tdef hae' hre']
          rw [linkInterp_toModelAt_agree_tdef hae' hre' V O hO w
            (tmNoConst_mono (fun m hm'' => by
              rcases hm'' with rfl | rfl; exact Or.inr (Or.inr ha'Mem); exact Or.inr (Or.inr hr'Mem)) u hnc)]
          exact hden V O hO w hnc

/-! ## Satisfaction of `cdef` and `tdef` in `linkModel D V` -/

/-- Every constant definition `DefTag.cdef n rhs` whose forgotten RHS is in `D` holds in
`linkModel D V` at every type instance and valuation. -/
theorem sat_cdef_link {D : List LinkDef} (hwf : LinkDAGWF [] [] D) {n : OTName} {rhs : Term}
    (hcwf : CdefWF rhs) (hm : LinkDef.cdef n (forgetAll rhs) ∈ D) (V : NeVar) :
    Sat (defSeqs (.cdef n rhs)) (linkModel D V) := by
  obtain ⟨suf, lC, lT, _, _, hwfS, hconst, hden⟩ := linkInterp_split_cdef hwf hm
  obtain ⟨_, hneq, _, hcd, hncF, _, _, _, _⟩ := hwfS
  obtain ⟨hcl, ⟨wR⟩, hcov⟩ := hcwf
  let F := forgetAll rhs
  have wF : Wt [] F F.typeOf := by
    have w1 := forgetAllWt wR
    rwa [forgetAll_eraseTm, forgetTy_eraseTy, ← forgetAll_typeOf] at w1
  have hcovF : ∀ P, tyVarsAll P F.typeOf → TyIn P F := hcd.2.2
  have atInst : ∀ (σ : String → HolType),
      Holds (linkModel D V) (tmTySubst σ (cdefSeq n rhs).2) := by
    intro σ
    rw [cdefSeq, tmTySubst_semEq]
    refine (holds_semEq _).mpr
      ⟨instWtR σ (Wt.const [] n (.def (eraseTm rhs)) (eraseTy rhs.typeOf) 0), instWtR σ wR, ?_⟩
    show (linkModel D V).const n (.def (eraseTm rhs)) (tySubst σ (eraseTy rhs.typeOf)) =
      denote (linkModel D V) (Γ := []) () (instWtR σ wR)
    apply eq_of_heq
    let O := (linkInterp D).op
    let hO := (linkInterp D).opNe
    let σ' : String → HolType := fun v => forgetTy (σ v)
    have hL1 : HEq ((linkModel D V).const n (.def (eraseTm rhs)) (tySubst σ (eraseTy rhs.typeOf)))
        (cdefVal (linkInterp suf) V O hO F (forgetTy (tySubst σ (eraseTy rhs.typeOf)))) := by
      show HEq ((linkInterp D).const V O hO n (tySubst σ (eraseTy rhs.typeOf))) _
      rw [hconst V O hO _, linkInterp_cdef hneq]
      simp only [extConstInterp, ite_eq_left rfl]
      exact cast_heq _ _
    have hty : forgetTy (tySubst σ (eraseTy rhs.typeOf)) = tySubst σ' F.typeOf := by
      rw [forgetTy_tySubst, forgetTy_eraseTy, forgetAll_typeOf]
    have hL2 : HEq (cdefVal (linkInterp suf) V O hO F (forgetTy (tySubst σ (eraseTy rhs.typeOf))))
        (denote ((linkInterp suf).toModelAt V O hO) (Γ := []) () (instWtR σ' wF)) := by
      rw [hty]
      exact cdefVal_spec (linkInterp suf) V O hO wF hcovF σ'
    have hL3 : denote ((linkInterp suf).toModelAt V O hO) (Γ := []) () (instWtR σ' wF) =
        denote (linkModel D V) (Γ := []) () (instWtR σ' wF) :=
      (hden V O hO (instWtR σ' wF) (tmNoConst_tmTySubst σ' F hncF)).symm
    have hR1 : HEq (denote (linkModel D V) (Γ := []) () (instWtR σ wR))
        (denote (linkModel D V) (Γ := []) () (forgetAllWt (instWtR σ wR))) :=
      denote_forgetAll_model (O := O) rfl (fun nm _ ty => linkInterp_const_forget D V O hO nm ty)
        (linkModel D V).fvar (linkModel D V).fvar (instWtR σ wR)
        (by
          have hcl' := closedTm_inst σ (eraseTm rhs) hcl
          exact leafAll_mono (fun _ _ _ _ => trivial) (fun _ _ hf => hf.elim) (fun _ _ => trivial) _ hcl')
        () () trivial
    have htmEq : forgetAll (tmTySubst σ (eraseTm rhs)) = tmTySubst σ' F := by
      rw [forgetAll_tmTySubst, forgetAll_eraseTm]
    have hR2 : HEq (denote (linkModel D V) (Γ := []) () (forgetAllWt (instWtR σ wR)))
        (denote (linkModel D V) (Γ := []) () (instWtR σ' wF)) :=
      denote_heq_of_eq (linkModel D V) htmEq hty (forgetAllWt (instWtR σ wR)) (instWtR σ' wF) ()
    exact hL1.trans (hL2.trans ((heq_of_eq hL3).trans (hR2.symm.trans hR1.symm)))
  rw [defSeqs_cdef]
  refine sat_of_instances (fun q hq => ?_) (fun q hq => ?_) (fun q hq σ => ?_)
  all_goals rw [List.mem_singleton] at hq; subst hq
  · refine ⟨rfl, ?_, ⟨wtSemEq (Wt.const [] _ _ _ 0) wR⟩⟩
    simp only [cdefSeq, closedTm, leafAll, semEqTerm]
    exact ⟨⟨trivial, trivial⟩, hcl⟩
  · have h := atInst σ0
    rwa [tmTySubst_σ0_of_erased (by
      simp [cdefSeq, semEqTerm, eraseTm, eraseTKind, eraseCProv, eraseTy, eraseTyKind,
        eraseTyList, eraseTyProv, arrowAt, boolAt, eraseTm_idem, eraseTy_idem])] at h
  · exact atInst σ

/-- A `cdef` defining equation with forgotten terms (`([], c = F)`) holds in `linkModel D V`. -/
theorem sat_cdef_forgotten_eq {D : List LinkDef} (hwf : LinkDAGWF [] [] D) {c : OTName} {F : Term}
    (hm : LinkDef.cdef c F ∈ D) (V : NeVar) :
    Sat [([], semEqTerm (.mk 0 (.const c .undef F.typeOf)) F F.typeOf)] (linkModel D V) := by
  obtain ⟨suf, lC, lT, _, _, hwfS, _, _⟩ := linkInterp_split_cdef hwf hm
  obtain ⟨_, _, hfr, hcd, _, _, _, _, _⟩ := hwfS
  have heF : eraseTm F = F := by rw [← hfr, eraseTm_of_forgetAll, hfr]
  have heT : eraseTy F.typeOf = F.typeOf := by rw [← typeOf_erase, heF]
  have hcwf : CdefWF F := by
    obtain ⟨hcl, hw, hcov⟩ := hcd
    exact ⟨heF.symm ▸ hcl, heF.symm ▸ heT.symm ▸ hw, fun P hP => heF.symm ▸ hcov P (heT ▸ hP)⟩
  have hsat := sat_cdef_link hwf hcwf (by rwa [hfr]) V
  rw [defSeqs_cdef] at hsat
  have hFA := sat_forgetAll_of_sat D V (hs := []) (c := (cdefSeq c F).2)
    (by
      obtain ⟨_, ⟨w⟩, _⟩ := hcd
      refine ⟨?_⟩
      show Wt [] (semEqTerm (.mk 0 (.const c (.def (eraseTm F)) (eraseTy F.typeOf)))
        (eraseTm F) (eraseTy F.typeOf)) (boolAt 0)
      rw [heF, heT]
      exact wtSemEq (Wt.const [] _ _ _ 0) w)
    (fun _ h => by cases h) hsat
  have hEqF : forgetAll (cdefSeq c F).2 = semEqTerm (.mk 0 (.const c .undef F.typeOf)) F F.typeOf := by
    have hft : forgetTy F.typeOf = F.typeOf := by rw [← forgetAll_typeOf, hfr]
    simp [cdefSeq, semEqTerm, forgetAll, forgetAll_eraseTm, forgetTy_eraseTy, forgetTy_arrow,
      forgetTy_bool, hfr, hft]
  simpa only [List.map_nil, hEqF] using hFA

/-- Every type definition `DefTag.tdef` whose forgotten predicate is in `D` holds in
`linkModel D V` whenever its predicate is inhabited at every type instance. -/
theorem sat_tdef_link {D : List LinkDef} (hwf : LinkDAGWF [] [] D)
    {tn a r : OTName} {vs : List String} {pred wit : Term} {waxs : List Ax} {wdefs : List DefTag}
    (htwf : TdefWF pred vs) (hm : LinkDef.tdef tn a r vs (forgetAll pred) ∈ D) (V : NeVar)
    (hinh : TdefInh (linkModel D V) (.tdef tn a r vs pred wit waxs wdefs)) :
    Sat (defSeqs (.tdef tn a r vs pred wit waxs wdefs)) (linkModel D V) := by
  obtain ⟨suf, lC, lT, _, _, hwfS, htd, hop, hca, hcr, hden⟩ := linkInterp_split_tdef hwf hm
  obtain ⟨htnL, htnb, htna, _, _, _, _, _, hfp, htdE, hncP, hnoP, hnoR, hinstP, hsuf⟩ := hwfS
  obtain ⟨hcl, ⟨wp⟩, hv, hvars⟩ := htwf
  let P := forgetAll pred
  let O := (linkInterp D).op
  let hO := (linkInterp D).opNe
  let Osuf := (linkInterp suf).op
  let hOsuf := (linkInterp suf).opNe
  have wP : Wt [] P (arrowAt 0 (firstArg P.typeOf) (boolAt 0)) := by
    have w1 := forgetAllWt wp
    rwa [forgetAll_eraseTm, forgetTy_arrow, forgetTy_bool, forgetTy_firstArg, ← forgetAll_typeOf,
      forgetAll_eraseTm] at w1
  let AsOf (σ : String → HolType) : List Type :=
    semTyList V.1 (opLift O) (tySubstList σ (tvars vs))
  have hA_ne : ∀ σ A, A ∈ AsOf σ → Nonempty A := fun σ =>
    semTyList_nonempty _ _ V.2 (opLift_ne hO) _
  have hAs_forget : ∀ σ,
      semTyList V.1 (opLift O) (tySubstList (fun v => forgetTy (σ v)) (tvars vs)) = AsOf σ := by
    intro σ
    rw [← forgetTyList_tvars vs, ← forgetTyList_tySubst σ (tvars vs), semTyList_forgetTyList]
  have hnoR' : TyNoOp (fun m => m ∈ tn :: lT) (firstArg P.typeOf) :=
    tyNoOp_mono (fun m hm => by simpa [List.mem_cons] using hm) _ hnoR
  have hnoP' : TmNoOp (fun m => m ∈ tn :: lT) P :=
    tmNoOp_mono (fun m hm => by simpa [List.mem_cons] using hm) _ hnoP
  have hR_car : ∀ σ,
      semTy V.1 (opLift O) (tySubst σ (firstArg (eraseTm pred).typeOf)) =
        ((linkInterp D).td tn (AsOf σ)).R := by
    intro σ
    rw [htd (AsOf σ)]
    unfold tdefData
    rw [dite_eq_left (hA_ne σ)]
    show semTy V.1 (opLift O) (tySubst σ (firstArg (eraseTm pred).typeOf)) =
      semTy (bindV vs (AsOf σ)) (opLift Osuf) (firstArg P.typeOf)
    rw [← semTy_forgetTy V.1 O _, forgetTy_tySubst, forgetTy_firstArg, ← forgetAll_typeOf,
      forgetAll_eraseTm]
    have hX : ∀ v, v ∈ vs → semTy V.1 (opLift O) (forgetTy (σ v)) = bindV vs (AsOf σ) v := by
      intro v hv
      rw [semTy_forgetTy, show AsOf σ = vs.map (fun w => semTy V.1 (opLift O) (σ w)) from
        semTyList_inst_tvars V.1 (opLift O) σ vs]
      exact (bindV_map (fun w => semTy V.1 (opLift O) (σ w)) vs v hv).symm
    exact carrier_coh_L V ⟨bindV vs (AsOf σ), bindV_ne vs _ (hA_ne σ)⟩ O Osuf hop
      (fun v => forgetTy (σ v)) hX (firstArg P.typeOf) htdE.2.2.2 hnoR'
  have hT_car : ∀ σ,
      semTy V.1 (opLift O) (tySubst σ (tdTy tn (eraseTm pred) vs)) =
        carOf ((linkInterp D).td tn (AsOf σ)) := by
    intro σ
    show opLift O tn (.def (eraseTm pred) vs) (AsOf σ) = carOf ((linkInterp D).td tn (AsOf σ))
    rw [opLift_nonprim O htnb htna]
    rfl
  have hAbs_car : ∀ σ,
      semTy V.1 (opLift O) (arrowAt 0 (tySubst σ (firstArg (eraseTm pred).typeOf))
          (tySubst σ (tdTy tn (eraseTm pred) vs))) =
        (((linkInterp D).td tn (AsOf σ)).R → carOf ((linkInterp D).td tn (AsOf σ))) := by
    intro σ
    show (semTy V.1 (opLift O) (tySubst σ (firstArg (eraseTm pred).typeOf)) →
      semTy V.1 (opLift O) (tySubst σ (tdTy tn (eraseTm pred) vs))) = _
    rw [hR_car σ, hT_car σ]
  have hRep_car : ∀ σ,
      semTy V.1 (opLift O) (arrowAt 0 (tySubst σ (tdTy tn (eraseTm pred) vs))
          (tySubst σ (firstArg (eraseTm pred).typeOf))) =
        (carOf ((linkInterp D).td tn (AsOf σ)) → ((linkInterp D).td tn (AsOf σ)).R) := by
    intro σ
    show (semTy V.1 (opLift O) (tySubst σ (tdTy tn (eraseTm pred) vs)) →
      semTy V.1 (opLift O) (tySubst σ (firstArg (eraseTm pred).typeOf))) = _
    rw [hR_car σ, hT_car σ]
  have hAbs_val : ∀ σ,
      (linkModel D V).const a (.abs tn (.def (eraseTm pred) vs))
          (arrowAt 0 (tySubst σ (firstArg (eraseTm pred).typeOf)) (tySubst σ (tdTy tn (eraseTm pred) vs))) =
        cast (hAbs_car σ).symm (absMap ((linkInterp D).td tn (AsOf σ))) := by
    intro σ
    show (linkInterp D).const V O hO a _ = _
    rw [hca V O hO _]
    have hargs : absArgs (forgetTy (arrowAt 0 (tySubst σ (firstArg (eraseTm pred).typeOf))
        (tySubst σ (tdTy tn (eraseTm pred) vs)))) = some (tySubstList (fun v => forgetTy (σ v)) (tvars vs)) := by
      rw [forgetTy_arrow, forgetTy_tySubst]
      simp [absArgs, forgetTy, forgetTyList_tySubst, forgetTyList_tvars, tySubst, arrowAt, tdTy, HolType.kind]
    exact linkAbsVal_apply V O hO hargs (hAs_forget σ) (hAbs_car σ)
  have hRep_val : ∀ σ,
      (linkModel D V).const r (.rep tn (.def (eraseTm pred) vs))
          (arrowAt 0 (tySubst σ (tdTy tn (eraseTm pred) vs)) (tySubst σ (firstArg (eraseTm pred).typeOf))) =
        cast (hRep_car σ).symm (repMap ((linkInterp D).td tn (AsOf σ))) := by
    intro σ
    show (linkInterp D).const V O hO r _ = _
    rw [hcr V O hO _]
    have hargs : repArgs (forgetTy (arrowAt 0 (tySubst σ (tdTy tn (eraseTm pred) vs))
        (tySubst σ (firstArg (eraseTm pred).typeOf)))) = some (tySubstList (fun v => forgetTy (σ v)) (tvars vs)) := by
      rw [forgetTy_arrow, forgetTy_tySubst]
      simp [repArgs, forgetTy, forgetTyList_tySubst, forgetTyList_tvars, tySubst, arrowAt, tdTy, HolType.kind]
    exact linkRepVal_apply V O hO hargs (hAs_forget σ) (hRep_car σ)
  have absRep_inst : ∀ σ, Holds (linkModel D V)
      (tmTySubst σ (semEqTerm (tdAbsRepL tn a r (eraseTm pred) vs (firstArg (eraseTm pred).typeOf))
        (tdAbsRepR tn (eraseTm pred) vs)
        (arrowAt 0 (tdTy tn (eraseTm pred) vs) (tdTy tn (eraseTm pred) vs)))) := by
    intro σ
    rw [tmTySubst_semEq]
    refine (holds_semEq _).mpr
      ⟨instWtR σ (wtAbsRepL tn a r (eraseTm pred) vs _),
       instWtR σ (wtAbsRepR tn (eraseTm pred) vs), ?_⟩
    funext x
    have hx : ∀ (h : ([tySubst σ (tdTy tn (eraseTm pred) vs)] : List HolType)[0]? =
        some (tySubst σ (tdTy tn (eraseTm pred) vs))),
        envGet [tySubst σ (tdTy tn (eraseTm pred) vs)]
          (envWith (tySubst σ (tdTy tn (eraseTm pred) vs)) (Γ := []) x ()) 0 _ h = x :=
      fun h => (envGet_proof_irrel _ h rfl).trans (envGet_zero (Γ := []) x ())
    simp only [instWtR, wtAbsRepL, wtAbsRepR, denote, hx]
    show ((linkModel D V).const a (.abs tn (.def (eraseTm pred) vs))
        (arrowAt 0 (tySubst σ (firstArg (eraseTm pred).typeOf)) (tySubst σ (tdTy tn (eraseTm pred) vs))) :
          semTy V.1 (opLift O) (tySubst σ (firstArg (eraseTm pred).typeOf)) →
            semTy V.1 (opLift O) (tySubst σ (tdTy tn (eraseTm pred) vs)))
      (((linkModel D V).const r (.rep tn (.def (eraseTm pred) vs))
        (arrowAt 0 (tySubst σ (tdTy tn (eraseTm pred) vs)) (tySubst σ (firstArg (eraseTm pred).typeOf))) :
          semTy V.1 (opLift O) (tySubst σ (tdTy tn (eraseTm pred) vs)) →
            semTy V.1 (opLift O) (tySubst σ (firstArg (eraseTm pred).typeOf))) x) = x
    rw [hAbs_val σ, hRep_val σ]
    exact cast_abs_rep (hR_car σ).symm (hT_car σ).symm
      (absMap ((linkInterp D).td tn (AsOf σ))) (repMap ((linkInterp D).td tn (AsOf σ)))
      (absMap_repMap _) _ _ x
  have repAbs_inst : ∀ σ, Holds (linkModel D V)
      (tmTySubst σ (semEqTerm (tdRepAbsL tn a r (eraseTm pred) vs (firstArg (eraseTm pred).typeOf))
        (tdRepAbsR (eraseTm pred) (firstArg (eraseTm pred).typeOf))
        (arrowAt 0 (firstArg (eraseTm pred).typeOf) (boolAt 0)))) := by
    intro σ
    rw [tmTySubst_semEq]
    refine (holds_semEq _).mpr
      ⟨instWtR σ (wtRepAbsL tn a r (eraseTm pred) vs _),
       instWtR σ (wtRepAbsR (eraseTm pred) _ wp), ?_⟩
    let σ' : String → HolType := fun v => forgetTy (σ v)
    let V_As : NeVar := ⟨bindV vs (AsOf σ), bindV_ne vs _ (hA_ne σ)⟩
    have hX : ∀ v, v ∈ vs → semTy V.1 (opLift O) (σ' v) = V_As.1 v := by
      intro v hv
      show semTy V.1 (opLift O) (forgetTy (σ v)) = bindV vs (AsOf σ) v
      rw [semTy_forgetTy, show AsOf σ = vs.map (fun w => semTy V.1 (opLift O) (σ w)) from
        semTyList_inst_tvars V.1 (opLift O) σ vs]
      exact (bindV_map (fun w => semTy V.1 (opLift O) (σ w)) vs v hv).symm
    have hP_coh : HEq (denote ((linkInterp suf).toModelAt V O hO) (Γ := []) () (instWtR σ' wP))
        (denote ((linkInterp suf).toModel V_As) (Γ := []) () wP) :=
      linkInterp_denote_coh hsuf V V_As O Osuf hO hOsuf hop σ' hX wP hnoP' htdE.2.2.1 hinstP
    have hP_agree : denote (linkModel D V) (Γ := []) () (instWtR σ' wP) =
        denote ((linkInterp suf).toModelAt V O hO) (Γ := []) () (instWtR σ' wP) :=
      hden V O hO (instWtR σ' wP) (tmNoConst_tmTySubst σ' P hncP)
    have hP_forg : HEq (denote (linkModel D V) (Γ := []) () (instWtR σ wp))
        (denote (linkModel D V) (Γ := []) () (forgetAllWt (instWtR σ wp))) :=
      denote_forgetAll_model (O := O) rfl (fun nm _ ty => linkInterp_const_forget D V O hO nm ty)
        (linkModel D V).fvar (linkModel D V).fvar (instWtR σ wp)
        (by
          have hcl' := closedTm_inst σ (eraseTm pred) hcl
          exact leafAll_mono (fun _ _ _ _ => trivial) (fun _ _ hf => hf.elim) (fun _ _ => trivial) _ hcl')
        () () trivial
    have hP_eq : HEq (denote (linkModel D V) (Γ := []) () (forgetAllWt (instWtR σ wp)))
        (denote (linkModel D V) (Γ := []) () (instWtR σ' wP)) :=
      denote_heq_of_eq (linkModel D V)
        (by rw [forgetAll_tmTySubst, forgetAll_eraseTm])
        (by rw [forgetTy_tySubst, forgetTy_arrow, forgetTy_bool, forgetTy_firstArg, ← forgetAll_typeOf,
          forgetAll_eraseTm])
        (forgetAllWt (instWtR σ wp)) (instWtR σ' wP) ()
    have hP_td : HEq ((linkInterp D).td tn (AsOf σ)).pred
        (denote ((linkInterp suf).toModel V_As) (Γ := []) () wP) := by
      rw [htd (AsOf σ)]
      unfold tdefData
      rw [dite_eq_left (hA_ne σ)]
      apply heq_of_eq
      funext y
      show (if hw : Nonempty (Wt [] P (arrowAt 0 (firstArg P.typeOf) (boolAt 0))) then
          appPred (denote ((linkInterp suf).toModel V_As) (Γ := []) () (Classical.choice hw)) y
        else False) = _
      rw [dite_eq_left (⟨wP⟩ : Nonempty _)]
      unfold appPred
      rw [denote_unique _ (Classical.choice ⟨wP⟩) wP ()]
    have hP : HEq (denote (linkModel D V) (Γ := []) () (instWtR σ wp))
        ((linkInterp D).td tn (AsOf σ)).pred :=
      hP_forg.trans (hP_eq.trans ((heq_of_eq hP_agree).trans (hP_coh.trans hP_td.symm)))
    have hinh' : ∃ y, ((linkInterp D).td tn (AsOf σ)).pred y :=
      exists_of_heq_pred (hR_car σ).symm hP (hinh σ (instWtR σ wp))
    funext x
    have hx : ∀ (h : ([tySubst σ (firstArg (eraseTm pred).typeOf)] : List HolType)[0]? =
        some (tySubst σ (firstArg (eraseTm pred).typeOf))),
        envGet [tySubst σ (firstArg (eraseTm pred).typeOf)]
          (envWith (tySubst σ (firstArg (eraseTm pred).typeOf)) (Γ := []) x ()) 0 _ h = x :=
      fun h => (envGet_proof_irrel _ h rfl).trans (envGet_zero (Γ := []) x ())
    simp only [instWtR, wtRepAbsL, wtRepAbsR, wtSemEq, wtEqConst, denote, hx]
    have hlc : lcAt ([] : List HolType).length (tmTySubst σ (eraseTm pred)) = true :=
      wt_lc (instWtR σ wp)
    have hrhs : denote (linkModel D V) (Γ := [tySubst σ (firstArg (eraseTm pred).typeOf)])
        (envWith (tySubst σ (firstArg (eraseTm pred).typeOf)) (Γ := []) x ())
        (instWtR σ (weakenUnder [] [firstArg (eraseTm pred).typeOf] (Γ := []) wp (wt_lc wp))) =
        denote (linkModel D V) (Γ := []) () (instWtR σ wp) :=
      (denote_unique (linkModel D V) (Γ := [tySubst σ (firstArg (eraseTm pred).typeOf)]) _
        (weakenUnder [] [tySubst σ (firstArg (eraseTm pred).typeOf)] (Γ := []) (instWtR σ wp) hlc) _).trans
        (denote_weakenUnder (linkModel D V) [] [tySubst σ (firstArg (eraseTm pred).typeOf)] []
          (instWtR σ wp) hlc () (envWith _ (Γ := []) x ()) ())
    refine Eq.trans ?_ (congrFun hrhs x).symm
    have heqc : (linkModel D V).const eqName .undef
        (arrowAt 0 (tySubst σ (firstArg (eraseTm pred).typeOf))
          (arrowAt 0 (tySubst σ (firstArg (eraseTm pred).typeOf)) (tySubst σ (boolAt 0)))) =
        fun u v => u = v := (linkModel D V).eqStd _ 0 0 0
    rw [heqc]
    show (((linkModel D V).const r (.rep tn (.def (eraseTm pred) vs))
        (arrowAt 0 (tySubst σ (tdTy tn (eraseTm pred) vs)) (tySubst σ (firstArg (eraseTm pred).typeOf))) :
          semTy V.1 (opLift O) (tySubst σ (tdTy tn (eraseTm pred) vs)) →
            semTy V.1 (opLift O) (tySubst σ (firstArg (eraseTm pred).typeOf)))
      (((linkModel D V).const a (.abs tn (.def (eraseTm pred) vs))
        (arrowAt 0 (tySubst σ (firstArg (eraseTm pred).typeOf)) (tySubst σ (tdTy tn (eraseTm pred) vs))) :
          semTy V.1 (opLift O) (tySubst σ (firstArg (eraseTm pred).typeOf)) →
            semTy V.1 (opLift O) (tySubst σ (tdTy tn (eraseTm pred) vs))) x) = x) =
      appPred (denote (linkModel D V) (Γ := []) () (instWtR σ wp)) x
    rw [hAbs_val σ, hRep_val σ]
    exact cast_rep_abs (hR_car σ).symm (hT_car σ).symm
      (absMap ((linkInterp D).td tn (AsOf σ))) (repMap ((linkInterp D).td tn (AsOf σ)))
      _ _ hP (repMap_absMap _ hinh') _ _ x
  have hp : eraseTm (eraseTm pred) = eraseTm pred := eraseTm_idem pred
  simp only [defSeqs, rTy_erase]
  apply sat_of_instances
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl
    · refine ⟨rfl, ?_, ⟨wtSemEq (wtAbsRepL tn a r _ vs _) (wtAbsRepR tn _ vs)⟩⟩
      simp [closedTm, leafAll, semEqTerm, tdAbsRepL, tdAbsRepR, tdAbsC, tdRepC]
    · refine ⟨rfl, ?_, ⟨wtSemEq (wtRepAbsL tn a r _ vs _) (wtRepAbsR _ _ wp)⟩⟩
      simp only [closedTm] at hcl
      simp [closedTm, leafAll, semEqTerm, tdRepAbsL, tdRepAbsR, tdAbsC, tdRepC, hcl]
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl
    · have h := absRep_inst σ0
      rwa [tmTySubst_σ0_of_erased (by
        simp [semEqTerm, tdAbsRepL, tdAbsRepR, tdAbsC, tdRepC, tdTy, eraseTm, eraseTKind,
          eraseCProv, eraseTyProv, eraseTy, eraseTyKind, eraseTyList, arrowAt, boolAt, hp,
          eraseTyList_tvars, eraseTy_idem, ← rTy_erase])] at h
    · have h := repAbs_inst σ0
      rwa [tmTySubst_σ0_of_erased (by
        simp [semEqTerm, tdRepAbsL, tdRepAbsR, tdAbsC, tdRepC, tdTy, eraseTm, eraseTKind,
          eraseCProv, eraseTyProv, eraseTy, eraseTyKind, eraseTyList, arrowAt, boolAt, hp,
          eraseTyList_tvars, eraseTy_idem, ← rTy_erase])] at h
  · intro q hq σ
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl
    · exact absRep_inst σ
    · exact repAbs_inst σ

/-- Every definition (and recursively every definition inside a `tdef`'s existence theorem)
matches an entry in the DAG `D`. -/
def DefInDAG (D : List LinkDef) : DefTag → Prop
  | .cdef n rhs => LinkDef.cdef n (forgetAll rhs) ∈ D
  | .tdef tn a r vs pred _ _ wdefs =>
    LinkDef.tdef tn a r vs (forgetAll pred) ∈ D ∧ ∀ d', d' ∈ wdefs → DefInDAG D d'

/-- A recorded definition (`cdef` or `tdef`) holds in `linkModel D V` once its existence-theorem
axioms do, discharging type-definition inhabitedness by induction on `DefOk`. -/
theorem sat_defOk_link {D : List LinkDef} (hwf : LinkDAGWF [] [] D) (V : NeVar) {s : Store}
    {d : DefTag} (hd : DefOk s d) (hin : DefInDAG D d)
    (hax : ∀ a, a ∈ defAxs d → Sat [axSeq a] (linkModel D V)) :
    Sat (defSeqs d) (linkModel D V) := by
  induction hd with
  | cdef n rhs _ h₂ =>
    simp only [DefInDAG] at hin
    exact sat_cdef_link hwf h₂ hin V
  | tdef tn a r vs pred wit waxs wdefs _ h₂ _ _ _ h₆ ih =>
    simp only [DefInDAG] at hin
    have hdefs : Sat (wdefs.flatMap defSeqs) (linkModel D V) :=
      sat_flatMap fun d' hd' => ih d' hd' (hin.2 d' hd') fun x hx =>
        hax x (List.mem_append_right _ (mem_defsAxs hd' hx))
    have haxs : Sat (waxs.map axSeq) (linkModel D V) := sat_of_singles fun q hq => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
      exact hax x (List.mem_append_left _ hx)
    have hw := sat_of_deriv h₆ (by rw [thAxs]; exact sat_append haxs hdefs)
    exact sat_tdef_link hwf h₂ hin.1 V (tdefInh_of_sat hw (deriv_wt h₆).1)

/-! ## The semantic linking theorem (`linked_sem_sat`) -/

/-- A sequent with forgotten terms `q` is covered by `q'` (possibly via a type substitution `σ`). -/
def CoversF (q' q : List Term × Term) : Prop :=
  ∃ σ : String → HolType,
    tmTySubst σ q'.2 = q.2 ∧ ∀ h, h ∈ q'.1 → tmTySubst σ h ∈ q.1

theorem sat_coversF {q' q : List Term × Term} {M : Model} (h : Sat [q'] M) (hc : CoversF q' q)
    (hc' : IsBool q'.2) (hh' : ∀ x, x ∈ q'.1 → IsBool x) (hh : ∀ x, x ∈ q.1 → IsBool x) :
    Sat [q] M := by
  obtain ⟨σ, hconcl, hhyps⟩ := hc
  have hmem : (q'.1, q'.2) ∈ [q'] := by cases q'; exact List.mem_cons_self
  have d₀ : Deriv [q'] q'.1 q'.2 := Deriv.ax q'.1 q'.2 hmem hc' hh'
  have d₁ : Deriv [q'] (q'.1.map (tmTySubst σ)) q.2 := hconcl ▸ Deriv.instTy _ _ σ d₀
  have d₂ : Deriv [q'] q.1 q.2 := Deriv.weaken _ q.1 q.2 d₁ (fun x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact hhyps y hy) hh
  exact sat_of_deriv d₂ h

/-- Forgotten sequent of an exported theorem. -/
def forgetThm (th : Thm) : List Term × Term :=
  (th.hyps.map forgetAll, forgetAll th.concl)

/-- Forgotten sequent of a recorded axiom. -/
def forgetAx (a : Ax) : List Term × Term :=
  (a.hyps.map forgetAll, forgetAll a.concl)

/-- An axiom `a` is semantically resolved in DAG `D` after exports `prev`. -/
def SemAxResolved (D : List LinkDef) (Open : List (List Term × Term)) (prev : List Thm) (a : Ax) :
    Prop :=
  NoFvCollision (eraseTm a.concl :: a.hyps.map eraseTm) ∧
  (forgetAx a ∈ Open ∨
    (∃ th', th' ∈ prev ∧ CoversF (forgetThm th') (forgetAx a)) ∨
    (∃ c F, LinkDef.cdef c F ∈ D ∧
      CoversF ([], semEqTerm (.mk 0 (.const c .undef F.typeOf)) F F.typeOf) (forgetAx a)))

/-- A list of checked articles links semantically under DAG `D`. -/
def SemLinkedFrom (D : List LinkDef) (Open : List (List Term × Term)) :
    List Thm → List Report → Prop
  | _, [] => True
  | prev, r :: rs =>
    (∀ th, th ∈ r.exports →
      (∀ d, d ∈ th.defs → DefInDAG D d) ∧
      (∀ a, a ∈ th.axioms → SemAxResolved D Open prev a)) ∧
    SemLinkedFrom D Open (prev ++ r.exports) rs

/-- Every theorem exported by `checkText` satisfies `IsBool` on its conclusion and hypotheses. -/
theorem thm_isBool {text : String} {r : Report} (h : checkText text = .ok r)
    {th : Thm} (hth : th ∈ r.exports) :
    IsBool (eraseTm th.concl) ∧ ∀ x, x ∈ th.hyps.map eraseTm → IsBool x :=
  deriv_wt (checkText_derivable h th hth)

theorem map_forgetAll_eraseTm (l : List Term) :
    (l.map eraseTm).map forgetAll = l.map forgetAll := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, forgetAll_eraseTm, ih]

/-- Semantic linking theorem covering both constant definitions and type definitions (`defineTypeOp`),
with full provenance erasure (`forgetTy` + `forgetC`), type-instantiation resolution, and
automatic constant-definition equation discharge. -/
theorem linked_sem_sat {D : List LinkDef} (hwf : LinkDAGWF [] [] D)
    {Open : List (List Term × Term)} (V : NeVar)
    (hOpen : Sat Open (linkModel D V)) :
    ∀ (arts : List (String × Report)) (prev : List Thm),
      (∀ p, p ∈ arts → checkText p.1 = .ok p.2) →
      (∀ p, p ∈ arts → ∀ th, th ∈ p.2.exports → ∀ a, a ∈ th.axioms →
        IsBool (eraseTm a.concl) ∧ ∀ x, x ∈ a.hyps.map eraseTm → IsBool x) →
      (∀ th, th ∈ prev → Sat [forgetThm th] (linkModel D V) ∧
        IsBool (eraseTm th.concl) ∧ ∀ x, x ∈ th.hyps.map eraseTm → IsBool x) →
      SemLinkedFrom D Open prev (arts.map Prod.snd) →
      ∀ p, p ∈ arts → ∀ th, th ∈ p.2.exports →
        Sat [(th.hyps.map eraseTm, eraseTm th.concl)] (linkModel D V) ∧
        Sat [forgetThm th] (linkModel D V)
  | [], _, _, _, _, _ => fun _ hp => absurd hp List.not_mem_nil
  | (text, r) :: arts, prev, hchk, haxB, hprev, hlink => by
    obtain ⟨hhere, hrest⟩ := hlink
    have hr : ∀ th, th ∈ r.exports →
        Sat [(th.hyps.map eraseTm, eraseTm th.concl)] (linkModel D V) ∧
        Sat [forgetThm th] (linkModel D V) := by
      intro th hth
      obtain ⟨hdefsIn, hres⟩ := hhere th hth
      have hc := hchk (text, r) List.mem_cons_self
      obtain ⟨s, _, hok⟩ := checkText_exports_ok hc th hth
      have htb := thm_isBool hc hth
      have haxs : Sat (th.axioms.map axSeq) (linkModel D V) := by
        refine sat_of_singles fun q hq' => ?_
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hq'
        obtain ⟨hnc, hcase⟩ := hres a ha
        obtain ⟨habC, habH⟩ := haxB (text, r) List.mem_cons_self th hth a ha
        have hFA : Sat [forgetAx a] (linkModel D V) := by
          rcases hcase with ho | ⟨th', hth', hcov⟩ | ⟨c, F, hcm, hcov⟩
          · exact sat_mem hOpen ho
          · obtain ⟨hsat', hbc', hbh'⟩ := hprev th' hth'
            refine sat_coversF hsat' hcov
              (hbc'.elim fun w => ⟨by
                show Wt [] (forgetAll th'.concl) (boolAt 0)
                rw [← forgetAll_eraseTm]; exact forgetAllWt w⟩)
              (fun x hx => by
                simp only [forgetThm] at hx
                obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
                obtain ⟨w⟩ := hbh' (eraseTm y) (List.mem_map_of_mem hy)
                exact ⟨by rw [← forgetAll_eraseTm]; exact forgetAllWt w⟩)
              (fun x hx => by
                simp only [forgetAx] at hx
                obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
                obtain ⟨w⟩ := habH (eraseTm y) (List.mem_map_of_mem hy)
                exact ⟨by rw [← forgetAll_eraseTm]; exact forgetAllWt w⟩)
          · obtain ⟨suf, _, _, _, _, hwfS, _, _⟩ := linkInterp_split_cdef hwf hcm
            obtain ⟨_, _, _, ⟨_, ⟨wF⟩, _⟩, _, _, _, _, _⟩ := hwfS
            refine sat_coversF (sat_cdef_forgotten_eq hwf hcm V) hcov
              ⟨wtSemEq (Wt.const [] _ _ _ 0) wF⟩
              (fun _ hx => by cases hx)
              (fun x hx => by
                simp only [forgetAx] at hx
                obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
                obtain ⟨w⟩ := habH (eraseTm y) (List.mem_map_of_mem hy)
                exact ⟨by rw [← forgetAll_eraseTm]; exact forgetAllWt w⟩)
        have hFA' : Sat [((a.hyps.map eraseTm).map forgetAll, forgetAll (eraseTm a.concl))]
            (linkModel D V) := by
          rw [map_forgetAll_eraseTm, forgetAll_eraseTm]
          exact hFA
        exact sat_of_forgetAll D V habC habH hnc hFA'
      have hdefs : Sat (th.defs.flatMap defSeqs) (linkModel D V) :=
        sat_flatMap fun d hd => sat_defOk_link hwf V (hok.defs d hd) (hdefsIn d hd) fun a ha =>
          sat_mem haxs (List.mem_map_of_mem (hok.cover d hd a ha))
      have hsatTh : Sat [(th.hyps.map eraseTm, eraseTm th.concl)] (linkModel D V) :=
        sat_of_deriv hok.deriv (by rw [thAxs]; exact sat_append haxs hdefs)
      have hsatF : Sat [forgetThm th] (linkModel D V) := by
        have h1 := sat_forgetAll_of_sat D V htb.1 htb.2 hsatTh
        rw [map_forgetAll_eraseTm, forgetAll_eraseTm] at h1
        exact h1
      exact ⟨hsatTh, hsatF⟩
    intro p hp th hth
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hr th hth
    · refine linked_sem_sat hwf V hOpen arts (prev ++ r.exports)
        (fun p' hp' => hchk p' (List.mem_cons_of_mem _ hp'))
        (fun p' hp' => haxB p' (List.mem_cons_of_mem _ hp'))
        (fun th' hth' => ?_) hrest p hp th hth
      rcases List.mem_append.mp hth' with h | h
      · exact hprev th' h
      · exact ⟨(hr th' h).2, thm_isBool (hchk (text, r) List.mem_cons_self) h⟩

/-! ## Non-instance fallback characterization, extended `StdBase` axioms, and explicit `SeqTrue` propagation -/

/-- Whenever `T` is NOT a type instance of a well-typed RHS `rhs` (`Wt [] rhs ty0`), `cdefVal`
explicitly falls back to `Classical.choice`. This is why `InstSigTm (sigOf D)` is checked on every
DAG entry and every exported theorem. -/
theorem cdefVal_fallback_of_not_inst (I : LinkInterp) (V : NeVar)
    (O : OTName → List Type → Type) (hO : ∀ n As, Nonempty (O n As))
    {rhs : Term} {ty0 T : HolType} (w : Wt [] rhs ty0)
    (hnot : ∀ σ : String → HolType, tySubst σ ty0 ≠ T) :
    cdefVal I V O hO rhs T =
      Classical.choice (semTy_nonempty V.1 (opLift O) V.2 (opLift_ne hO) T) := by
  unfold cdefVal
  refine dite_eq_right ?_
  rintro ⟨ty1, σ, ⟨w1⟩, he⟩
  have hty : ty1 = ty0 := wt_unique w1 w
  subst hty
  exact hnot σ he

section ExtendedStdBaseAxioms
open BaseTerms PanZk.Tactics.HolMetaTac

/-- `!(f : A -> B). (\x. f x) = f` (`ETA_AX`). -/
def axEta : Term :=
  ap (cn allName (ar (ar (ar (tv "A") (tv "B")) bo) bo))
    (lm (ar (tv "A") (tv "B"))
      (ap (ap (cn eqName (ar (ar (tv "A") (tv "B")) (ar (ar (tv "A") (tv "B")) bo)))
        (lm (tv "A") (ap (bv 1 (ar (tv "A") (tv "B"))) (bv 0 (tv "A")) (tv "B")) (ar (tv "A") (tv "B")))
        (ar (ar (tv "A") (tv "B")) bo))
        (bv 0 (ar (tv "A") (tv "B"))) bo)
      (ar (ar (tv "A") (tv "B")) bo)) bo

/-- `~(T = F) /\ ~(F = T)` (open axiom in HOL4 `bool` / Pancake closure). -/
def axNotTF : Term :=
  ap (ap (cn andName (ar bo (ar bo bo)))
    (ap (cn notName (ar bo bo))
      (ap (ap (cn eqName (ar bo (ar bo bo))) (cn tName bo) (ar bo bo)) (cn fName bo) bo) bo) (ar bo bo))
    (ap (cn notName (ar bo bo))
      (ap (ap (cn eqName (ar bo (ar bo bo))) (cn fName bo) (ar bo bo)) (cn tName bo) bo) bo) bo

/-- `F = !(x : bool). x` (open axiom in HOL4 `bool` / Pancake closure). -/
def axFDef : Term :=
  ap (ap (cn eqName (ar bo (ar bo bo))) (cn fName bo) (ar bo bo))
    (ap (cn allName (ar (ar bo bo) bo)) (lm bo (bv 0 bo) (ar bo bo)) bo) bo

/-- `(!(x : bool). ~~x = x) /\ (~T = F) /\ (~F = T)` (open axiom in HOL4 `bool` / Pancake closure). -/
def axNotClauses : Term :=
  ap (ap (cn andName (ar bo (ar bo bo)))
    (ap (cn allName (ar (ar bo bo) bo))
      (lm bo (ap (ap (cn eqName (ar bo (ar bo bo)))
        (ap (cn notName (ar bo bo)) (ap (cn notName (ar bo bo)) (bv 0 bo) bo) bo) (ar bo bo))
        (bv 0 bo) bo) (ar bo bo)) bo) (ar bo bo))
    (ap (ap (cn andName (ar bo (ar bo bo)))
      (ap (ap (cn eqName (ar bo (ar bo bo))) (ap (cn notName (ar bo bo)) (cn tName bo) bo) (ar bo bo))
        (cn fName bo) bo) (ar bo bo))
      (ap (ap (cn eqName (ar bo (ar bo bo))) (ap (cn notName (ar bo bo)) (cn fName bo) bo) (ar bo bo))
        (cn tName bo) bo) bo) bo

/-- `!(t : bool). (T /\ t) = t`. -/
def axAndTLeft : Term :=
  ap (cn allName (ar (ar bo bo) bo))
    (lm bo (ap (ap (cn eqName (ar bo (ar bo bo)))
      (ap (ap (cn andName (ar bo (ar bo bo))) (cn tName bo) (ar bo bo)) (bv 0 bo) bo) (ar bo bo))
      (bv 0 bo) bo) (ar bo bo)) bo

/-- `!(t : bool). ~(t /\ ~t)`. -/
def axNotAndNot : Term :=
  ap (cn allName (ar (ar bo bo) bo))
    (lm bo (ap (cn notName (ar bo bo))
      (ap (ap (cn andName (ar bo (ar bo bo))) (bv 0 bo) (ar bo bo))
        (ap (cn notName (ar bo bo)) (bv 0 bo) bo) bo) bo) (ar bo bo)) bo

/-- `(T /\ t) = t` (free variable `t : bool`, as exported in HOL4 Pancake closure). -/
def axAndTLeftFv : Term :=
  ap (ap (cn eqName (ar bo (ar bo bo)))
    (ap (ap (cn andName (ar bo (ar bo bo))) (cn tName bo) (ar bo bo)) (fv ⟨["t"]⟩ bo) bo) (ar bo bo))
    (fv ⟨["t"]⟩ bo) bo

/-- `~(t /\ ~t)` (free variable `t : bool`, as exported in HOL4 Pancake closure). -/
def axNotAndNotFv : Term :=
  ap (cn notName (ar bo bo))
    (ap (ap (cn andName (ar bo (ar bo bo))) (fv ⟨["t"]⟩ bo) (ar bo bo))
      (ap (cn notName (ar bo bo)) (fv ⟨["t"]⟩ bo) bo) bo) bo

/-- `(! f) = (! x. f x)` (free variable `f : A -> bool`, as exported in HOL4 Pancake closure). -/
def axForallEtaFv : Term :=
  ap (ap (cn eqName (ar bo (ar bo bo)))
    (ap (cn allName (ar (ar (tv "A") bo) bo)) (fv ⟨["f"]⟩ (ar (tv "A") bo)) bo) (ar bo bo))
    (ap (cn allName (ar (ar (tv "A") bo) bo))
      (lm (tv "A") (ap (fv ⟨["f"]⟩ (ar (tv "A") bo)) (bv 0 (tv "A")) bo) (ar (tv "A") bo)) bo) bo

/-- `(? f) = (? x. f x)` (free variable `f : A -> bool`, as exported in HOL4 Pancake closure). -/
def axExistsEtaFv : Term :=
  ap (ap (cn eqName (ar bo (ar bo bo)))
    (ap (cn exName (ar (ar (tv "A") bo) bo)) (fv ⟨["f"]⟩ (ar (tv "A") bo)) bo) (ar bo bo))
    (ap (cn exName (ar (ar (tv "A") bo) bo))
      (lm (tv "A") (ap (fv ⟨["f"]⟩ (ar (tv "A") bo)) (bv 0 (tv "A")) bo) (ar (tv "A") bo)) bo) bo

def wtAxEta : Wt [] axEta bo := by derive_hol_wt [axEta]
def wtAxNotTF : Wt [] axNotTF bo := by derive_hol_wt [axNotTF]
def wtAxFDef : Wt [] axFDef bo := by derive_hol_wt [axFDef]
def wtAxNotClauses : Wt [] axNotClauses bo := by derive_hol_wt [axNotClauses]
def wtAxAndTLeft : Wt [] axAndTLeft bo := by derive_hol_wt [axAndTLeft]
def wtAxNotAndNot : Wt [] axNotAndNot bo := by derive_hol_wt [axNotAndNot]
def wtAxAndTLeftFv : Wt [] axAndTLeftFv bo := by derive_hol_wt [axAndTLeftFv]
def wtAxNotAndNotFv : Wt [] axNotAndNotFv bo := by derive_hol_wt [axNotAndNotFv]
def wtAxForallEtaFv : Wt [] axForallEtaFv bo := by derive_hol_wt [axForallEtaFv]
def wtAxExistsEtaFv : Wt [] axExistsEtaFv bo := by derive_hol_wt [axExistsEtaFv]

theorem axEta_true {N : Model} (h : StdBase N) : holds N wtAxEta () := by
  hol_std_denote h [wtAxEta]; intro f; rfl

theorem axNotTF_true {N : Model} (h : StdBase N) : holds N wtAxNotTF () := by
  hol_std_denote h [wtAxNotTF]
  exact ⟨fun he => cast he trivial, fun he => cast he.symm trivial⟩

theorem axFDef_true {N : Model} (h : StdBase N) : holds N wtAxFDef () := by
  hol_std_denote h [wtAxFDef]
  exact propext ⟨False.elim, fun hx => hx False⟩

theorem axNotClauses_true {N : Model} (h : StdBase N) : holds N wtAxNotClauses () := by
  hol_std_denote h [wtAxNotClauses]
  refine ⟨fun x => propext ⟨Classical.byContradiction, fun hx hn => hn hx⟩,
    propext ⟨fun h => h trivial, False.elim⟩,
    propext ⟨fun _ => trivial, fun _ hf => hf⟩⟩

theorem axAndTLeft_true {N : Model} (h : StdBase N) : holds N wtAxAndTLeft () := by
  hol_std_denote h [wtAxAndTLeft]
  intro t; exact propext ⟨And.right, fun ht => ⟨trivial, ht⟩⟩

theorem axNotAndNot_true {N : Model} (h : StdBase N) : holds N wtAxNotAndNot () := by
  hol_std_denote h [wtAxNotAndNot]
  intro t ⟨ht, hnt⟩; exact hnt ht

theorem axAndTLeftFv_true {N : Model} (h : StdBase N) : holds N wtAxAndTLeftFv () := by
  hol_std_denote h [wtAxAndTLeftFv]
  exact propext ⟨And.right, fun ht => ⟨trivial, ht⟩⟩

theorem axNotAndNotFv_true {N : Model} (h : StdBase N) : holds N wtAxNotAndNotFv () := by
  hol_std_denote h [wtAxNotAndNotFv]
  rintro ⟨ht, hnt⟩; exact hnt ht

theorem axForallEtaFv_true {N : Model} (h : StdBase N) : holds N wtAxForallEtaFv () := by
  hol_std_denote h [wtAxForallEtaFv]; rfl

theorem axExistsEtaFv_true {N : Model} (h : StdBase N) : holds N wtAxExistsEtaFv () := by
  hol_std_denote h [wtAxExistsEtaFv]; rfl

/-- Additional HOL4 base boolean/extensionality axioms proved directly in every `StdBase` model
(covering open axioms emitted by HOL4 `bool` across the 99 Pancake and 8 Candle articles). -/
def stdBaseExtraAxioms : List Term :=
  [axEta, axNotTF, axFDef, axNotClauses, axAndTLeft, axNotAndNot,
   axAndTLeftFv, axNotAndNotFv, axForallEtaFv, axExistsEtaFv]

/-- Combined set of all 23 `StdBase`-discharged axioms (`BoolDefs.axioms ++ stdBaseExtraAxioms`). -/
def stdBaseAllAxioms : List Term := BoolDefs.axioms ++ stdBaseExtraAxioms

theorem stdBaseExtra_holds {N : Model} (h : StdBase N) :
    ∀ b, b ∈ stdBaseExtraAxioms → ∃ w : Wt [] b (boolAt 0), holds N w () := by
  intro b hb
  simp only [stdBaseExtraAxioms, List.mem_cons, List.mem_nil_iff, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨wtAxEta, axEta_true h⟩
  · exact ⟨wtAxNotTF, axNotTF_true h⟩
  · exact ⟨wtAxFDef, axFDef_true h⟩
  · exact ⟨wtAxNotClauses, axNotClauses_true h⟩
  · exact ⟨wtAxAndTLeft, axAndTLeft_true h⟩
  · exact ⟨wtAxNotAndNot, axNotAndNot_true h⟩
  · exact ⟨wtAxAndTLeftFv, axAndTLeftFv_true h⟩
  · exact ⟨wtAxNotAndNotFv, axNotAndNotFv_true h⟩
  · exact ⟨wtAxForallEtaFv, axForallEtaFv_true h⟩
  · exact ⟨wtAxExistsEtaFv, axExistsEtaFv_true h⟩

theorem stdBaseAll_holds {N : Model} (h : StdBase N) :
    ∀ b, b ∈ stdBaseAllAxioms → ∃ w : Wt [] b (boolAt 0), holds N w () := by
  intro b hb
  rcases List.mem_append.mp hb with hb | hb
  · exact boolDefs_holds h b hb
  · exact stdBaseExtra_holds h b hb

/-- `StdBase` is invariant under changing the free-variable valuation `φ`. -/
theorem StdBase.setFvar {N : Model} (h : StdBase N)
    (φ : (n : OTName) → (ty : HolType) → semTy N.var N.op ty) :
    StdBase (N.setFvar φ) :=
  ⟨h.sT, h.sF, h.sNot, h.sAnd, h.sOr, h.sImp, h.sAll, h.sEx, h.sSel⟩

/-- Every axiom in `stdBaseAllAxioms` (`BoolDefs.axioms` plus `stdBaseExtraAxioms`) holds in
`linkModel D V` at every type instance `σ` and every free-variable valuation `φ` (even for
axioms with free variables!), provided `LinkDAGWF [] [] D` and `NoBaseRedef D`. -/
theorem stdBaseAllAxioms_sat_linkModel {D : List LinkDef} (hwf : LinkDAGWF [] [] D)
    (hnb : NoBaseRedef D) (V : NeVar) :
    Sat (stdBaseAllAxioms.map fun b => ([], b)) (linkModel D V) := by
  have hStd := stdBase_linkModel hwf hnb V
  refine ⟨fun φ q hq _ => ?_, fun σ φ q hq _ => ?_⟩
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hq
    exact stdBaseAll_holds (hStd.setFvar φ) b hb
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hq
    exact stdBaseAll_holds ((hStd.reindex σ).setFvar φ) b hb

end ExtendedStdBaseAxioms

/-! ## Explicit `SeqTrue` hypothesis propagation & zero-silent-hypotheses laws -/

/-- Monotonicity (weakening) of `SeqTrue`: adding hypotheses preserves sequent truth. -/
theorem seqTrue_weaken {M : Model} {hs hs' : List Term} {c : Term}
    (h : SeqTrue M hs c) (hsub : ∀ x, x ∈ hs → x ∈ hs') : SeqTrue M hs' c :=
  fun h' => h fun x hx => h' x (hsub x hx)

/-- Semantic cut rule for `SeqTrue`: if `hs ⊢ c` holds in `M` and every hypothesis in `hs` follows
from `hs'` in `M`, then `hs' ⊢ c` holds in `M`. -/
theorem seqTrue_cut {M : Model} {hs hs' : List Term} {c : Term}
    (h : SeqTrue M hs c) (hcut : ∀ x, x ∈ hs → SeqTrue M hs' x) : SeqTrue M hs' c :=
  fun h' => h fun x hx => hcut x hx h'

/-- Explicit `SeqTrue` form of `linked_sem_sat`: for every article, export `th`, type substitution
`σ`, and valuation `φ`, both the erased sequent and the fully forgotten sequent hold as `SeqTrue`
in `((linkModel D V).reindex σ).setFvar φ` (preserving `th.hyps` explicitly with zero silent
hypotheses). When `th.hyps = []`, the conclusion holds unconditionally! -/
theorem linked_sem_seqTrue {D : List LinkDef} (hwf : LinkDAGWF [] [] D)
    {Open : List (List Term × Term)} (V : NeVar)
    (hOpen : Sat Open (linkModel D V))
    (arts : List (String × Report))
    (hchk : ∀ p, p ∈ arts → checkText p.1 = .ok p.2)
    (haxB : ∀ p, p ∈ arts → ∀ th, th ∈ p.2.exports → ∀ a, a ∈ th.axioms →
      IsBool (eraseTm a.concl) ∧ ∀ x, x ∈ a.hyps.map eraseTm → IsBool x)
    (hlink : SemLinkedFrom D Open [] (arts.map Prod.snd)) :
    ∀ p, p ∈ arts → ∀ th, th ∈ p.2.exports →
      (∀ σ φ,
        SeqTrue (((linkModel D V).reindex σ).setFvar φ) (th.hyps.map eraseTm) (eraseTm th.concl) ∧
        SeqTrue (((linkModel D V).reindex σ).setFvar φ) (th.hyps.map forgetAll) (forgetAll th.concl)) ∧
      (th.hyps = [] → ∀ σ φ,
        Holds (((linkModel D V).reindex σ).setFvar φ) (eraseTm th.concl) ∧
        Holds (((linkModel D V).reindex σ).setFvar φ) (forgetAll th.concl)) := by
  have hmain := linked_sem_sat hwf V hOpen arts [] hchk haxB
    (fun _ h => absurd h List.not_mem_nil) hlink
  intro p hp th hth
  obtain ⟨hE, hF⟩ := hmain p hp th hth
  refine ⟨fun σ φ => ⟨hE.2 σ φ _ List.mem_cons_self, hF.2 σ φ _ List.mem_cons_self⟩,
    fun hnil σ φ => ?_⟩
  have h1 := hE.2 σ φ _ List.mem_cons_self
  have h2 := hF.2 σ φ _ List.mem_cons_self
  simp only [hnil, List.map_nil, forgetThm] at h1 h2
  exact ⟨h1 fun _ h => absurd h List.not_mem_nil, h2 fun _ h => absurd h List.not_mem_nil⟩

/-- Negative falsifier: dropping hypotheses from `SeqTrue` is unsound! In `linkModel [] V`,
`[F] ⊢ F` is trivially true (`SeqTrue`), whereas `[] ⊢ F` is strictly false. -/
theorem seqTrue_dropped_hyp_unsound (V : NeVar) :
    let fTm : Term := BaseTerms.cn fName BaseTerms.bo
    SeqTrue (linkModel [] V) [fTm] fTm ∧ ¬ SeqTrue (linkModel [] V) [] fTm := by
  intro fTm
  refine ⟨fun h => h fTm List.mem_cons_self, fun h => ?_⟩
  have hf := h (fun _ hm => absurd hm List.not_mem_nil)
  have hStd : StdBase (linkModel [] V) :=
    stdBase_linkModel (D := []) trivial (fun _ hm => absurd hm List.not_mem_nil) V
  let wf : Wt [] fTm (boolAt 0) := Wt.const [] fName .undef (boolAt 0) 0
  have hh := (holds_of_wt (linkModel [] V) wf).mp hf
  unfold holds at hh
  simp only [wf] at hh
  have hF : (linkModel [] V).const fName .undef (boolAt 0) = False := eq_of_heq hStd.sF
  exact cast hF hh

end PanZk.HolMeta

/-- info: 'PanZk.HolMeta.linked_sem_sat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PanZk.HolMeta.linked_sem_sat

/-- info: 'PanZk.HolMeta.stdBaseAllAxioms_sat_linkModel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PanZk.HolMeta.stdBaseAllAxioms_sat_linkModel

/-- info: 'PanZk.HolMeta.linked_sem_seqTrue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PanZk.HolMeta.linked_sem_seqTrue
