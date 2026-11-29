import PanZk.HolMeta.Sem

/-!
A defined type as a type operator of a model.

`Interp` interprets the constants at every assignment of nonempty carriers to
the type variables. `tdInterp` extends one by the type operator that
`defineTypeOp` introduces: at arguments `As` its carrier is the subset of the
representing type, read with the type variables bound to `As`, that the
defining predicate cuts out. `typeDef_absRep` and `typeDef_repAbs` are the two
theorems the kernel returns, true in the extension at every assignment. A
definition with no type variables is the case `vs = []`.
-/

namespace PanZk.HolMeta

open PanZk.OpenTheory
open Classical

theorem heq_app {A A' B B' : Type} (hA : A = A') (hB : B = B')
    {f : A → B} {f' : A' → B'} {a : A} {a' : A'}
    (hf : HEq f f') (ha : HEq a a') : HEq (f a) (f' a') := by
  subst hA hB
  cases hf
  cases ha
  rfl

theorem heq_fun {A A' B B' : Type} (hA : A = A') (hB : B = B')
    {f : A → B} {f' : A' → B'}
    (h : ∀ a a', HEq a a' → HEq (f a) (f' a')) : HEq f f' := by
  subst hA hB
  exact heq_of_eq (funext fun a => eq_of_heq (h a a HEq.rfl))

/-- An assignment of nonempty carriers to the type variables. -/
def NeVar := {V : VarInterp // ∀ n, Nonempty (V n)}

structure Interp where
  op : OpInterp
  opNe : ∀ n prov As, (∀ A, A ∈ As → Nonempty A) → Nonempty (op n prov As)
  const : (V : NeVar) → OTName → CProv → (ty : HolType) → semTy V.1 op ty
  eqStd :
    ∀ (V : NeVar) (α : HolType) (iArr iArrB iBool : Nat),
      const V eqName .undef (arrowAt iArr α (arrowAt iArrB α (boolAt iBool))) =
        fun x y => x = y

def Interp.at (I : Interp) (V : NeVar)
    (φ : (n : OTName) → (ty : HolType) → semTy V.1 I.op ty) : Model where
  var := V.1
  op := I.op
  const := I.const V
  fvar := φ
  eqStd := I.eqStd V

/-- The model at `V` whose variables take the value of the undefined constant
of the same name. A closed term does not read them. -/
def Interp.dflt (I : Interp) (V : NeVar) : Model :=
  I.at V (fun n ty => I.const V n .undef ty)

mutual
theorem semTy_nonempty (V : VarInterp) (O : OpInterp) (hV : ∀ n, Nonempty (V n))
    (hO : ∀ n prov As, (∀ A, A ∈ As → Nonempty A) → Nonempty (O n prov As)) :
    (t : HolType) → Nonempty (semTy V O t)
  | .mk _ (.var n) => hV n
  | .mk _ (.op name prov args) => by
    match prov, args with
    | .undef, [] =>
      by_cases h : name.comps = ["bool"]
      · simp only [semTy, h, ite_true]
        exact ⟨True⟩
      · simp only [semTy, h, ite_false]
        exact hO _ _ _ (by simp)
    | .undef, [a] =>
      simp only [semTy]
      exact hO _ _ _ (by
        intro A hA
        simp at hA
        subst hA
        exact semTy_nonempty V O hV hO a)
    | .undef, [a, b] =>
      have hb := semTy_nonempty V O hV hO b
      by_cases h : name.comps = ["->"]
      · simp only [semTy, h, ite_true]
        exact hb.elim fun bv => ⟨fun _ => bv⟩
      · simp only [semTy, h, ite_false]
        exact hO _ _ _ (by
          intro A hA
          simp at hA
          cases hA with
          | inl hA => subst hA; exact semTy_nonempty V O hV hO a
          | inr hA => subst hA; exact hb)
    | .undef, a :: b :: c :: rest =>
      simp only [semTy]
      exact hO _ _ _ (by
        intro A hA
        simp at hA
        rcases hA with hA | hA | hA | hA
        · subst hA; exact semTy_nonempty V O hV hO a
        · subst hA; exact semTy_nonempty V O hV hO b
        · subst hA; exact semTy_nonempty V O hV hO c
        · exact semTyList_nonempty V O hV hO rest A hA)
    | .def _ _, args =>
      simp only [semTy]
      exact hO _ _ _ (semTyList_nonempty V O hV hO args)

theorem semTyList_nonempty (V : VarInterp) (O : OpInterp) (hV : ∀ n, Nonempty (V n))
    (hO : ∀ n prov As, (∀ A, A ∈ As → Nonempty A) → Nonempty (O n prov As)) :
    (ts : List HolType) → ∀ A, A ∈ semTyList V O ts → Nonempty A
  | [], _, hA => by simp [semTyList] at hA
  | t :: ts, A, hA => by
    simp only [semTyList, List.mem_cons] at hA
    cases hA with
    | inl h => subst h; exact semTy_nonempty V O hV hO t
    | inr h => exact semTyList_nonempty V O hV hO ts A h
end

/-!
## Agreement of two models on a term
-/

/-- A property of every constant, free variable and binder type of a term. -/
def leafAll (pc : OTName → CProv → HolType → Prop) (pf : OTName → HolType → Prop)
    (pt : HolType → Prop) : Term → Prop
  | .mk _ (.const n p ty) => pc n p ty
  | .mk _ (.fvar n ty) => pf n ty
  | .mk _ (.bvar _ _) => True
  | .mk _ (.app f a _) => leafAll pc pf pt f ∧ leafAll pc pf pt a
  | .mk _ (.abs bty body _) => pt bty ∧ leafAll pc pf pt body

theorem leafAll_mono {pc pc' : OTName → CProv → HolType → Prop}
    {pf pf' : OTName → HolType → Prop} {pt pt' : HolType → Prop}
    (hc : ∀ n p ty, pc n p ty → pc' n p ty) (hf : ∀ n ty, pf n ty → pf' n ty)
    (ht : ∀ ty, pt ty → pt' ty) :
    (t : Term) → leafAll pc pf pt t → leafAll pc' pf' pt' t
  | .mk _ (.const n p ty), h => hc n p ty h
  | .mk _ (.fvar n ty), h => hf n ty h
  | .mk _ (.bvar _ _), _ => trivial
  | .mk _ (.app f a _), h =>
    ⟨leafAll_mono hc hf ht f h.1, leafAll_mono hc hf ht a h.2⟩
  | .mk _ (.abs bty body _), h => ⟨ht bty h.1, leafAll_mono hc hf ht body h.2⟩

def EnvHEq {V O V' O'} : (Γ : List HolType) → Env V O Γ → Env V' O' Γ → Prop
  | [], _, _ => True
  | _ :: Γ, ρ, ρ' => HEq ρ.1 ρ'.1 ∧ EnvHEq Γ ρ.2 ρ'.2

theorem envGet_heq {V O V' O'} :
    (Γ : List HolType) → (ρ : Env V O Γ) → (ρ' : Env V' O' Γ) → EnvHEq Γ ρ ρ' →
    (i : Nat) → (ty : HolType) → (h : Γ[i]? = some ty) →
    HEq (envGet Γ ρ i ty h) (envGet Γ ρ' i ty h)
  | [], _, _, _, _, _, h => by simp at h
  | a :: Γ, ρ, ρ', hρ, 0, ty, h => by
    have hty : a = ty := by simpa using h
    subst hty
    exact hρ.1
  | _ :: Γ, ρ, ρ', hρ, i + 1, ty, h =>
    envGet_heq Γ ρ.2 ρ'.2 hρ.2 i ty (List.getElem?_cons_succ ▸ h)

/-- Two models give a term the same value when they agree on the carriers
of the types in `S` and on the term's constants and free variables, and every
type the term mentions is in `S`. The carriers are equal types, and the
values are equal across that equation. -/
theorem denote_heq (M M' : Model) (S : HolType → Prop)
    (hS : ∀ ty, S ty → semTy M.var M.op ty = semTy M'.var M'.op ty)
    (hArr : ∀ i a b, S (arrowAt i a b) ↔ (S a ∧ S b)) :
    {Γ : List HolType} → {t : Term} → {ty : HolType} → (w : Wt Γ t ty) →
    leafAll (fun n p ty => S ty ∧ HEq (M.const n p ty) (M'.const n p ty))
      (fun n ty => S ty ∧ HEq (M.fvar n ty) (M'.fvar n ty)) S t →
    (∀ x, x ∈ Γ → S x) →
    (ρ : Env M.var M.op Γ) → (ρ' : Env M'.var M'.op Γ) → EnvHEq Γ ρ ρ' →
    S ty ∧ HEq (denote M ρ w) (denote M' ρ' w)
  | Γ, _, _, .bvar _ i ty _ h, _, hΓ, ρ, ρ', hρ =>
    ⟨hΓ ty (List.mem_of_getElem? h), envGet_heq Γ ρ ρ' hρ i ty h⟩
  | _, _, _, .fvar _ _ _ _, hl, _, _, _, _ => hl
  | _, _, _, .const _ _ _ _ _, hl, _, _, _, _ => hl
  | _, _, _, .app _ _ _ dom cod _ _ wf wa, hl, hΓ, ρ, ρ', hρ => by
    have hf := denote_heq M M' S hS hArr wf hl.1 hΓ ρ ρ' hρ
    have ha := denote_heq M M' S hS hArr wa hl.2 hΓ ρ ρ' hρ
    have hdc := (hArr _ _ _).mp hf.1
    exact ⟨hdc.2, heq_app (hS dom hdc.1) (hS cod hdc.2) hf.2 ha.2⟩
  | Γ, _, _, .abs _ _ bty cod _ _ wb, hl, hΓ, ρ, ρ', hρ => by
    have hb : ∀ (v : semTy M.var M.op bty) (v' : semTy M'.var M'.op bty), HEq v v' →
        S cod ∧ HEq (denote M (envWith bty v ρ) wb) (denote M' (envWith bty v' ρ') wb) :=
      fun v v' hv => denote_heq M M' S hS hArr wb hl.2
        (by
          intro x hx
          cases hx with
          | head => exact hl.1
          | tail _ hx => exact hΓ x hx)
        (envWith bty v ρ) (envWith bty v' ρ') ⟨hv, hρ⟩
    have hcod : S cod :=
      (hb (M.fvar ⟨[]⟩ bty) (cast (hS bty hl.1) (M.fvar ⟨[]⟩ bty)) (cast_heq _ _).symm).1
    exact ⟨(hArr _ _ _).mpr ⟨hl.1, hcod⟩,
      heq_fun (hS bty hl.1) (hS cod hcod) fun v v' hv => (hb v v' hv).2⟩

/-!
## The operator
-/

mutual
/-- The type does not mention the operator `name` with provenance `prov`. -/
def tyAvoid (name : OTName) (prov : TyProv) : HolType → Prop
  | .mk _ (.var _) => True
  | .mk _ (.op n pr args) => ¬ (n = name ∧ pr = prov) ∧ tyAvoidList name prov args

def tyAvoidList (name : OTName) (prov : TyProv) : List HolType → Prop
  | [] => True
  | t :: ts => tyAvoid name prov t ∧ tyAvoidList name prov ts
end

mutual
/-- Every type variable of the type satisfies `P`. -/
def tyVarsAll (P : String → Prop) : HolType → Prop
  | .mk _ (.var n) => P n
  | .mk _ (.op _ _ args) => tyVarsAllList P args

def tyVarsAllList (P : String → Prop) : List HolType → Prop
  | [] => True
  | t :: ts => tyVarsAll P t ∧ tyVarsAllList P ts
end

mutual
theorem tyVarsAll_mono {P Q : String → Prop} (h : ∀ n, P n → Q n) :
    (t : HolType) → tyVarsAll P t → tyVarsAll Q t
  | .mk _ (.var n), ht => h n ht
  | .mk _ (.op _ _ args), ht => by
    simp only [tyVarsAll] at ht ⊢
    exact tyVarsAllList_mono h args ht

theorem tyVarsAllList_mono {P Q : String → Prop} (h : ∀ n, P n → Q n) :
    (ts : List HolType) → tyVarsAllList P ts → tyVarsAllList Q ts
  | [], _ => trivial
  | t :: ts, ht => ⟨tyVarsAll_mono h t ht.1, tyVarsAllList_mono h ts ht.2⟩
end

mutual
/-- A carrier depends only on the type variables that occur in the type. -/
theorem semTy_congrV (V V' : VarInterp) (O : OpInterp) :
    (t : HolType) → tyVarsAll (fun n => V n = V' n) t → semTy V O t = semTy V' O t
  | .mk _ (.var _), h => h
  | .mk _ (.op name prov args), h => by
    simp only [tyVarsAll] at h
    match prov, args, h with
    | .undef, [], _ => simp [semTy]
    | .undef, [a], h =>
      simp only [semTy]
      rw [semTy_congrV V V' O a h.1]
    | .undef, [a, b], h =>
      simp only [semTy]
      rw [semTy_congrV V V' O a h.1, semTy_congrV V V' O b h.2.1]
    | .undef, a :: b :: c :: rest, h =>
      simp only [semTy]
      rw [semTy_congrV V V' O a h.1, semTy_congrV V V' O b h.2.1,
        semTy_congrV V V' O c h.2.2.1, semTyList_congrV V V' O rest h.2.2.2]
    | .def _ _, args, h =>
      simp only [semTy]
      rw [semTyList_congrV V V' O args h]

theorem semTyList_congrV (V V' : VarInterp) (O : OpInterp) :
    (ts : List HolType) → tyVarsAllList (fun n => V n = V' n) ts →
      semTyList V O ts = semTyList V' O ts
  | [], _ => rfl
  | t :: ts, h => by
    simp only [semTyList]
    rw [semTy_congrV V V' O t h.1, semTyList_congrV V V' O ts h.2]
end

/-- Bind the type variables `vs` to the carriers `As`. -/
def bindV : List String → List Type → VarInterp
  | v :: vs, A :: As => fun n => if n = v then A else bindV vs As n
  | _, _ => fun _ => Unit

theorem bindV_ne : (vs : List String) → (As : List Type) →
    (∀ A, A ∈ As → Nonempty A) → ∀ n, Nonempty (bindV vs As n)
  | [], _, _, _ => ⟨()⟩
  | _ :: _, [], _, _ => ⟨()⟩
  | v :: vs, A :: As, h, n => by
    simp only [bindV]
    by_cases hn : n = v
    · rw [ite_eq_left hn]
      exact h A List.mem_cons_self
    · rw [ite_eq_right hn]
      exact bindV_ne vs As (fun B hB => h B (List.mem_cons_of_mem _ hB)) n

theorem bindV_map (V : VarInterp) : (vs : List String) → (n : String) → n ∈ vs →
    bindV vs (vs.map V) n = V n
  | [], _, h => by simp at h
  | v :: vs, n, h => by
    simp only [List.map, bindV]
    by_cases hn : n = v
    · rw [ite_eq_left hn, hn]
    · rw [ite_eq_right hn]
      cases h with
      | head => exact absurd rfl hn
      | tail _ h => exact bindV_map V vs n h

/-- The type variables `vs`, as types. -/
def tvars (vs : List String) : List HolType :=
  vs.map fun v => HolType.mk 0 (.var v)

theorem semTyList_tvars (V : VarInterp) (O : OpInterp) :
    (vs : List String) → semTyList V O (tvars vs) = vs.map V
  | [] => rfl
  | v :: vs => by
    have ih := semTyList_tvars V O vs
    simp only [tvars] at ih
    simp only [tvars, List.map, semTyList, semTy, ih]

theorem semTy_from_names_any (V : VarInterp) (O : OpInterp)
    (na nb nc : OTName) (α β : HolType) (i j k : Nat)
    (hna : na = arrowName) (hnb : nb = arrowName) (hnc : nc = boolName) (hab : α = β) :
    semTy V O (.mk i (.op na .undef [α,
      .mk j (.op nb .undef [β, .mk k (.op nc .undef [])])])) =
      (semTy V O α → semTy V O α → Prop) := by
  subst hna hnb hnc hab
  rfl

/-- Lean equality, when the constant is primitive equality at an equality type. -/
noncomputable def eqAt? (V : VarInterp) (O : OpInterp) (n : OTName) (prov : CProv) :
    (ty : HolType) → Option (semTy V O ty)
  | .mk i (.op na .undef [α, .mk j (.op nb .undef [β, .mk k (.op nc .undef [])])]) =>
    if h : n = eqName ∧ prov = .undef ∧
        na = arrowName ∧ nb = arrowName ∧ nc = boolName ∧ α = β then
      some ((semTy_from_names_any V O na nb nc α β i j k
        h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2).symm ▸ fun x y => x = y)
    else none
  | _ => none

theorem eqAt?_std (V : VarInterp) (O : OpInterp) (α : HolType) (i j k : Nat) :
    eqAt? V O eqName .undef (arrowAt i α (arrowAt j α (boolAt k))) =
      some (fun x y => x = y) := by
  simp only [eqAt?, arrowAt, boolAt]
  rfl

theorem eqAt?_not_undef (V : VarInterp) (O : OpInterp) (n : OTName) (prov : CProv)
    (hp : prov ≠ .undef) (ty : HolType) : eqAt? V O n prov ty = none := by
  unfold eqAt?
  split
  · exact dite_eq_right fun h => hp h.2.1
  · rfl

theorem cast_eqFn {A A' : Type} (h : A = A') (h2 : (A → A → Prop) = (A' → A' → Prop)) :
    cast h2 (fun x y : A => x = y) = fun x y : A' => x = y := by
  subst h
  rfl

theorem cast_abs_rep {R R' A A' : Type} (hR : R = R') (hA : A = A')
    (f : R → A) (g : A → R) (h : ∀ a, f (g a) = a)
    (hf : (R → A) = (R' → A')) (hg : (A → R) = (A' → R')) (a' : A') :
    cast hf f (cast hg g a') = a' := by
  subst hR hA
  exact h a'

theorem cast_rep_abs {R R' A A' : Type} (hR : R = R') (hA : A = A')
    (f : R → A) (g : A → R) (P : R → Prop) (P' : R' → Prop) (hP : HEq P' P)
    (h : ∀ r, (g (f r) = r) = P r)
    (hf : (R → A) = (R' → A')) (hg : (A → R) = (A' → R')) (r' : R') :
    (cast hg g (cast hf f r') = r') = P' r' := by
  subst hR hA
  cases hP
  exact h r'

/-- A constant instance depends only on the type variables of its type. -/
def Interp.Local (I : Interp) : Prop :=
  ∀ (V V' : NeVar) (c : OTName) (prov : CProv) (ty : HolType),
    tyVarsAll (fun n => V.1 n = V'.1 n) ty →
      HEq (I.const V c prov ty) (I.const V' c prov ty)

section TypeDef

variable (I : Interp) (name : OTName) (p : Term) (vs : List String) (rTy : HolType)
  (wp : Wt [] p (arrowAt 0 rTy (boolAt 0)))

/-- The defining predicate at the assignment `W`. -/
def tdPred (W : NeVar) : semTy W.1 I.op rTy → Prop :=
  denote (I.dflt W) (Γ := []) () wp

/-- `I.op`, with the new operator's carrier at `As` the subset of the
representing type that the predicate cuts out when `vs` are bound to `As`. -/
noncomputable def tdOp : OpInterp := fun n prov As =>
  if h : n = name ∧ prov = TyProv.def p vs ∧ ∀ A, A ∈ As → Nonempty A then
    {y : semTy (bindV vs As) I.op rTy //
      tdPred I p rTy wp ⟨bindV vs As, bindV_ne vs As h.2.2⟩ y}
  else I.op n prov As

theorem tdOp_new (As : List Type) (h : ∀ A, A ∈ As → Nonempty A) :
    tdOp I name p vs rTy wp name (TyProv.def p vs) As =
      {y : semTy (bindV vs As) I.op rTy //
        tdPred I p rTy wp ⟨bindV vs As, bindV_ne vs As h⟩ y} :=
  dite_eq_left ⟨rfl, rfl, h⟩

theorem tdOp_old (n : OTName) (prov : TyProv) (As : List Type)
    (hne : ¬ (n = name ∧ prov = TyProv.def p vs)) :
    tdOp I name p vs rTy wp n prov As = I.op n prov As :=
  dite_eq_right fun h => hne ⟨h.1, h.2.1⟩

mutual
/-- A type that does not mention the new operator keeps its carrier. -/
theorem semTy_tdOp_avoid (V : VarInterp) :
    (t : HolType) → tyAvoid name (TyProv.def p vs) t →
      semTy V (tdOp I name p vs rTy wp) t = semTy V I.op t
  | .mk _ (.var _), _ => rfl
  | .mk _ (.op n prov args), h => by
    simp only [tyAvoid] at h
    match prov, args, h with
    | .undef, [], h =>
      simp only [semTy]
      rw [tdOp_old I name p vs rTy wp n .undef [] h.1]
    | .undef, [a], h =>
      simp only [semTy]
      rw [tdOp_old I name p vs rTy wp n .undef _ h.1,
        semTy_tdOp_avoid V a h.2.1]
    | .undef, [a, b], h =>
      simp only [semTy]
      rw [tdOp_old I name p vs rTy wp n .undef _ h.1,
        semTy_tdOp_avoid V a h.2.1, semTy_tdOp_avoid V b h.2.2.1]
    | .undef, a :: b :: c :: rest, h =>
      simp only [semTy]
      rw [tdOp_old I name p vs rTy wp n .undef _ h.1,
        semTy_tdOp_avoid V a h.2.1, semTy_tdOp_avoid V b h.2.2.1,
        semTy_tdOp_avoid V c h.2.2.2.1, semTyList_tdOp_avoid V rest h.2.2.2.2]
    | .def q ws, args, h =>
      simp only [semTy]
      rw [tdOp_old I name p vs rTy wp n (.def q ws) _ h.1,
        semTyList_tdOp_avoid V args h.2]

theorem semTyList_tdOp_avoid (V : VarInterp) :
    (ts : List HolType) → tyAvoidList name (TyProv.def p vs) ts →
      semTyList V (tdOp I name p vs rTy wp) ts = semTyList V I.op ts
  | [], _ => rfl
  | t :: ts, h => by
    simp only [semTyList]
    rw [semTy_tdOp_avoid V t h.1, semTyList_tdOp_avoid V ts h.2]
end

end TypeDef

end PanZk.HolMeta
