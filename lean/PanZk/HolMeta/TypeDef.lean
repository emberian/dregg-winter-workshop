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

/-!
## An interpretation to extend

Every undefined operator is `Unit`, primitive equality is Lean equality, and
every other constant is an arbitrary element. It is local, so the hypotheses
of `typeDefInterp_repAbs` have an instance.
-/

theorem heq_eqFn {A A' : Type} (h : A = A') :
    HEq (fun x y : A => x = y) (fun x y : A' => x = y) := by
  subst h
  rfl

theorem heq_choice {A A' : Type} (h : A = A') (n : Nonempty A) (n' : Nonempty A') :
    HEq (Classical.choice n) (Classical.choice n') := by
  subst h
  rfl

theorem eqRec_heq_symm {A B : Type} (h : A = B) (x : B) : HEq (h.symm ▸ x : A) x := by
  subst h
  rfl

noncomputable def stdConst (V : NeVar) (O : OpInterp)
    (hO : ∀ n prov As, (∀ A, A ∈ As → Nonempty A) → Nonempty (O n prov As))
    (n : OTName) (prov : CProv) (ty : HolType) : semTy V.1 O ty :=
  match eqAt? V.1 O n prov ty with
  | some e => e
  | none => Classical.choice (semTy_nonempty V.1 O V.2 hO ty)

theorem eqAt?_cases (V : VarInterp) (O : OpInterp) (n : OTName) (prov : CProv)
    (ty : HolType) :
    (∃ i j k α, ty = arrowAt i α (arrowAt j α (boolAt k)) ∧ n = eqName ∧ prov = .undef) ∨
      eqAt? V O n prov ty = none := by
  unfold eqAt?
  split
  · rename_i i na α j nb β k nc
    by_cases h : n = eqName ∧ prov = .undef ∧
        na = arrowName ∧ nb = arrowName ∧ nc = boolName ∧ α = β
    · obtain ⟨hn, hp, rfl, rfl, rfl, rfl⟩ := h
      exact Or.inl ⟨i, j, k, α, rfl, hn, hp⟩
    · exact Or.inr (dite_eq_right h)
  · exact Or.inr rfl

theorem stdConst_local (V V' : NeVar) (O : OpInterp)
    (hO : ∀ n prov As, (∀ A, A ∈ As → Nonempty A) → Nonempty (O n prov As))
    (n : OTName) (prov : CProv) (ty : HolType)
    (hty : tyVarsAll (fun m => V.1 m = V'.1 m) ty) :
    HEq (stdConst V O hO n prov ty) (stdConst V' O hO n prov ty) := by
  have hcar := semTy_congrV V.1 V'.1 O ty hty
  have hstd : ∀ i j k α, ty = arrowAt i α (arrowAt j α (boolAt k)) → n = eqName →
      prov = .undef → HEq (stdConst V O hO n prov ty) (stdConst V' O hO n prov ty) := by
    intro i j k α hty' hn hp
    subst hty' hn hp
    unfold stdConst
    rw [eqAt?_std, eqAt?_std]
    simp only [arrowAt, tyVarsAll, tyVarsAllList] at hty
    exact heq_eqFn (semTy_congrV V.1 V'.1 O α hty.1)
  cases eqAt?_cases V.1 O n prov ty with
  | inl h =>
    obtain ⟨i, j, k, α, h1, h2, h3⟩ := h
    exact hstd i j k α h1 h2 h3
  | inr h =>
    cases eqAt?_cases V'.1 O n prov ty with
    | inl h' =>
      obtain ⟨i, j, k, α, h1, h2, h3⟩ := h'
      exact hstd i j k α h1 h2 h3
    | inr h' =>
      unfold stdConst
      rw [h, h']
      exact heq_choice hcar _ _

noncomputable def baseInterp : Interp where
  op := fun _ _ _ => Unit
  opNe := fun _ _ _ _ => ⟨()⟩
  const := fun V n prov ty => stdConst V (fun _ _ _ => Unit) (fun _ _ _ _ => ⟨()⟩) n prov ty
  eqStd := by
    intro V α iArr iArrB iBool
    unfold stdConst
    rw [eqAt?_std]

theorem baseInterp_local : baseInterp.Local :=
  fun V V' c prov ty hty =>
    stdConst_local V V' (fun _ _ _ => Unit) (fun _ _ _ _ => ⟨()⟩) c prov ty hty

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

theorem wt_lc : {Γ : List HolType} → {t : Term} → {ty : HolType} → Wt Γ t ty →
    lcAt Γ.length t = true
  | _, _, _, .bvar _ _ _ _ h => by
    simp only [lcAt, decide_eq_true_eq]
    exact (List.getElem?_eq_some_iff.mp h).1
  | _, _, _, .fvar _ _ _ _ => rfl
  | _, _, _, .const _ _ _ _ _ => rfl
  | _, _, _, .app _ _ _ _ _ _ _ wf wa => by
    simp only [lcAt, Bool.and_eq_true]
    exact ⟨wt_lc wf, wt_lc wa⟩
  | _, _, _, .abs _ _ _ _ _ _ wb => by
    simp only [lcAt]
    exact wt_lc wb

section TypeDefConst

variable (I : Interp) (name : OTName) (p : Term) (vs : List String) (rTy : HolType)
  (wp : Wt [] p (arrowAt 0 rTy (boolAt 0)))

/-- A type the definition may mention: it does not contain the new operator,
and its type variables are among `vs`. -/
def tdOld (ty : HolType) : Prop :=
  tyAvoid name (TyProv.def p vs) ty ∧ tyVarsAll (fun n => n ∈ vs) ty

theorem tdOld_arrow (i : Nat) (a b : HolType) :
    tdOld name p vs (arrowAt i a b) ↔ (tdOld name p vs a ∧ tdOld name p vs b) := by
  simp only [tdOld, arrowAt, tyAvoid, tyAvoidList, tyVarsAll, tyVarsAllList, and_true]
  constructor
  · intro h
    exact ⟨⟨h.1.2.1, h.2.1⟩, ⟨h.1.2.2, h.2.2⟩⟩
  · intro h
    exact ⟨⟨fun hc => TyProv.noConfusion hc.2, h.1.1, h.2.1⟩, h.1.2, h.2.2⟩

theorem mapNe (V : NeVar) : ∀ A, A ∈ vs.map V.1 → Nonempty A := by
  intro A hA
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp hA
  exact V.2 v

/-- `vs` bound to their carriers at `V`. It agrees with `V` on `vs`. -/
def tdBind (V : NeVar) : NeVar :=
  ⟨bindV vs (vs.map V.1), bindV_ne vs (vs.map V.1) (mapNe vs V)⟩

theorem tdOld_carrier (V : NeVar) (ty : HolType) (h : tdOld name p vs ty) :
    semTy V.1 (tdOp I name p vs rTy wp) ty = semTy (tdBind vs V).1 I.op ty :=
  (semTy_tdOp_avoid I name p vs rTy wp V.1 ty h.1).trans
    (semTy_congrV _ _ _ ty
      (tyVarsAll_mono (fun n hn => (bindV_map V.1 vs n hn).symm) ty h.2))

/-- The new type applied to its type variables. -/
def tdTy : HolType := .mk 0 (.op name (TyProv.def p vs) (tvars vs))

theorem tdTy_carrier (V : NeVar) :
    semTy V.1 (tdOp I name p vs rTy wp) (tdTy name p vs) =
      {y : semTy (tdBind vs V).1 I.op rTy // tdPred I p rTy wp (tdBind vs V) y} := by
  show tdOp I name p vs rTy wp name (TyProv.def p vs)
    (semTyList V.1 (tdOp I name p vs rTy wp) (tvars vs)) = _
  rw [semTyList_tvars]
  exact tdOp_new I name p vs rTy wp (vs.map V.1) (mapNe vs V)

variable (hw : ∀ W : NeVar, ∃ x, tdPred I p rTy wp W x)

include hw in
theorem tdOp_ne : ∀ n prov As, (∀ A, A ∈ As → Nonempty A) →
    Nonempty (tdOp I name p vs rTy wp n prov As) := by
  intro n prov As h
  by_cases hc : n = name ∧ prov = TyProv.def p vs
  · obtain ⟨rfl, rfl⟩ := hc
    rw [tdOp_new I n p vs rTy wp As h]
    obtain ⟨x, hx⟩ := hw ⟨bindV vs As, bindV_ne vs As h⟩
    exact ⟨⟨x, hx⟩⟩
  · rw [tdOp_old I name p vs rTy wp n prov As hc]
    exact I.opNe n prov As h

/-- `abs` at `V`, on the old carriers. -/
noncomputable def tdAbs (V : NeVar) : semTy (tdBind vs V).1 I.op rTy →
    {y : semTy (tdBind vs V).1 I.op rTy // tdPred I p rTy wp (tdBind vs V) y} :=
  typeOpAbs (Classical.choose (hw (tdBind vs V))) (Classical.choose_spec (hw (tdBind vs V)))

variable (hr : tdOld name p vs rTy)

include hr in
theorem tdAbsTy_carrier (V : NeVar) :
    (semTy (tdBind vs V).1 I.op rTy →
        {y : semTy (tdBind vs V).1 I.op rTy // tdPred I p rTy wp (tdBind vs V) y}) =
      semTy V.1 (tdOp I name p vs rTy wp) (arrowAt 0 rTy (tdTy name p vs)) := by
  show _ = (semTy V.1 (tdOp I name p vs rTy wp) rTy →
    semTy V.1 (tdOp I name p vs rTy wp) (tdTy name p vs))
  rw [tdOld_carrier I name p vs rTy wp V rTy hr, tdTy_carrier]

include hr in
theorem tdRepTy_carrier (V : NeVar) :
    ({y : semTy (tdBind vs V).1 I.op rTy // tdPred I p rTy wp (tdBind vs V) y} →
        semTy (tdBind vs V).1 I.op rTy) =
      semTy V.1 (tdOp I name p vs rTy wp) (arrowAt 0 (tdTy name p vs) rTy) := by
  show _ = (semTy V.1 (tdOp I name p vs rTy wp) (tdTy name p vs) →
    semTy V.1 (tdOp I name p vs rTy wp) rTy)
  rw [tdOld_carrier I name p vs rTy wp V rTy hr, tdTy_carrier]

/-- The constants of the extension. A constant at a type that does not mention
the new operator keeps its value. `abs` and `rep` at the generic type are the
subset maps. Primitive equality at a type that mentions the operator is Lean
equality on the new carrier. -/
noncomputable def tdConst (V : NeVar) (n : OTName) (pr : CProv) (ty : HolType) :
    semTy V.1 (tdOp I name p vs rTy wp) ty :=
  if h : tyAvoid name (TyProv.def p vs) ty then
    cast (semTy_tdOp_avoid I name p vs rTy wp V.1 ty h).symm (I.const V n pr ty)
  else if h : pr = CProv.abs name (TyProv.def p vs) ∧
      ty = arrowAt 0 rTy (tdTy name p vs) then
    h.2.symm ▸ cast (tdAbsTy_carrier I name p vs rTy wp hr V) (tdAbs I p vs rTy wp hw V)
  else if h : pr = CProv.rep name (TyProv.def p vs) ∧
      ty = arrowAt 0 (tdTy name p vs) rTy then
    h.2.symm ▸ cast (tdRepTy_carrier I name p vs rTy wp hr V) typeOpRep
  else
    stdConst V (tdOp I name p vs rTy wp) (tdOp_ne I name p vs rTy wp hw) n pr ty

theorem tdTy_not_avoid : ¬ tyAvoid name (TyProv.def p vs) (tdTy name p vs) := by
  simp [tdTy, tyAvoid]

theorem tdConst_abs (V : NeVar) (n : OTName) :
    tdConst I name p vs rTy wp hw hr V n (CProv.abs name (TyProv.def p vs))
        (arrowAt 0 rTy (tdTy name p vs)) =
      cast (tdAbsTy_carrier I name p vs rTy wp hr V) (tdAbs I p vs rTy wp hw V) := by
  have hna : ¬ tyAvoid name (TyProv.def p vs) (arrowAt 0 rTy (tdTy name p vs)) := by
    intro h
    simp only [arrowAt, tyAvoid, tyAvoidList] at h
    exact tdTy_not_avoid name p vs h.2.2.1
  unfold tdConst
  rw [dite_eq_right hna, dite_eq_left ⟨rfl, rfl⟩]

theorem tdConst_rep (V : NeVar) (n : OTName) :
    tdConst I name p vs rTy wp hw hr V n (CProv.rep name (TyProv.def p vs))
        (arrowAt 0 (tdTy name p vs) rTy) =
      cast (tdRepTy_carrier I name p vs rTy wp hr V) typeOpRep := by
  have hna : ¬ tyAvoid name (TyProv.def p vs) (arrowAt 0 (tdTy name p vs) rTy) := by
    intro h
    simp only [arrowAt, tyAvoid, tyAvoidList] at h
    exact tdTy_not_avoid name p vs h.2.1
  have hnabs : ¬ (CProv.rep name (TyProv.def p vs) = CProv.abs name (TyProv.def p vs) ∧
      arrowAt 0 (tdTy name p vs) rTy = arrowAt 0 rTy (tdTy name p vs)) :=
    fun h => CProv.noConfusion h.1
  unfold tdConst
  rw [dite_eq_right hna, dite_eq_right hnabs, dite_eq_left ⟨rfl, rfl⟩]

/-- The interpretation extended by the defined type. -/
noncomputable def tdInterp : Interp where
  op := tdOp I name p vs rTy wp
  opNe := tdOp_ne I name p vs rTy wp hw
  const := tdConst I name p vs rTy wp hw hr
  eqStd := by
    intro V α iArr iArrB iBool
    by_cases h : tyAvoid name (TyProv.def p vs)
        (arrowAt iArr α (arrowAt iArrB α (boolAt iBool)))
    · unfold tdConst
      rw [dite_eq_left h, I.eqStd V α iArr iArrB iBool]
      have hα : tyAvoid name (TyProv.def p vs) α := by
        simp only [arrowAt, tyAvoid, tyAvoidList] at h
        exact h.2.1
      exact cast_eqFn (semTy_tdOp_avoid I name p vs rTy wp V.1 α hα).symm _
    · have h1 : ¬ (CProv.undef = CProv.abs name (TyProv.def p vs) ∧
          arrowAt iArr α (arrowAt iArrB α (boolAt iBool)) =
            arrowAt 0 rTy (tdTy name p vs)) := fun hc => CProv.noConfusion hc.1
      have h2 : ¬ (CProv.undef = CProv.rep name (TyProv.def p vs) ∧
          arrowAt iArr α (arrowAt iArrB α (boolAt iBool)) =
            arrowAt 0 (tdTy name p vs) rTy) := fun hc => CProv.noConfusion hc.1
      unfold tdConst stdConst
      rw [dite_eq_right h, dite_eq_right h1, dite_eq_right h2, eqAt?_std]

end TypeDefConst

/-!
## The two theorems

The terms are the ones `defineTypeOp` builds, with every identifier zero:
`(λa. abs (rep a)) = (λa. a)` and `(λr. rep (abs r) = r) = (λr. p r)`.
-/

section TypeDefThms

variable (I : Interp) (name absN repN : OTName) (p : Term) (vs : List String) (rTy : HolType)
  (wp : Wt [] p (arrowAt 0 rTy (boolAt 0)))

def tdAbsC : Term :=
  .mk 0 (.const absN (.abs name (.def p vs)) (arrowAt 0 rTy (tdTy name p vs)))

def tdRepC : Term :=
  .mk 0 (.const repN (.rep name (.def p vs)) (arrowAt 0 (tdTy name p vs) rTy))

def tdAbsRepL : Term :=
  .mk 0 (.abs (tdTy name p vs)
    (.mk 0 (.app (tdAbsC name absN p vs rTy)
      (.mk 0 (.app (tdRepC name repN p vs rTy) (.mk 0 (.bvar 0 (tdTy name p vs))) rTy))
      (tdTy name p vs)))
    (arrowAt 0 (tdTy name p vs) (tdTy name p vs)))

def tdAbsRepR : Term :=
  .mk 0 (.abs (tdTy name p vs) (.mk 0 (.bvar 0 (tdTy name p vs)))
    (arrowAt 0 (tdTy name p vs) (tdTy name p vs)))

def wtAbsRepL : Wt [] (tdAbsRepL name absN repN p vs rTy)
    (arrowAt 0 (tdTy name p vs) (tdTy name p vs)) :=
  .abs [] _ (tdTy name p vs) (tdTy name p vs) 0 0
    (.app [tdTy name p vs] (tdAbsC name absN p vs rTy) _ rTy (tdTy name p vs) 0 0
      (.const _ absN _ _ 0)
      (.app [tdTy name p vs] (tdRepC name repN p vs rTy) _ (tdTy name p vs) rTy 0 0
        (.const _ repN _ _ 0)
        (.bvar [tdTy name p vs] 0 (tdTy name p vs) 0 rfl)))

def wtAbsRepR : Wt [] (tdAbsRepR name p vs)
    (arrowAt 0 (tdTy name p vs) (tdTy name p vs)) :=
  .abs [] _ (tdTy name p vs) (tdTy name p vs) 0 0
    (.bvar [tdTy name p vs] 0 (tdTy name p vs) 0 rfl)

def tdRepAbsL : Term :=
  .mk 0 (.abs rTy
    (semEqTerm
      (.mk 0 (.app (tdRepC name repN p vs rTy)
        (.mk 0 (.app (tdAbsC name absN p vs rTy) (.mk 0 (.bvar 0 rTy)) (tdTy name p vs)))
        rTy))
      (.mk 0 (.bvar 0 rTy)) rTy)
    (arrowAt 0 rTy (boolAt 0)))

def tdRepAbsR : Term :=
  .mk 0 (.abs rTy (.mk 0 (.app p (.mk 0 (.bvar 0 rTy)) (boolAt 0)))
    (arrowAt 0 rTy (boolAt 0)))

def wtRepAbsL : Wt [] (tdRepAbsL name absN repN p vs rTy) (arrowAt 0 rTy (boolAt 0)) :=
  .abs [] _ rTy (boolAt 0) 0 0
    (wtSemEq
      (.app [rTy] (tdRepC name repN p vs rTy) _ (tdTy name p vs) rTy 0 0
        (.const _ repN _ _ 0)
        (.app [rTy] (tdAbsC name absN p vs rTy) _ rTy (tdTy name p vs) 0 0
          (.const _ absN _ _ 0)
          (.bvar [rTy] 0 rTy 0 rfl)))
      (.bvar [rTy] 0 rTy 0 rfl))

def wtRepAbsR : Wt [] (tdRepAbsR p rTy) (arrowAt 0 rTy (boolAt 0)) :=
  .abs [] _ rTy (boolAt 0) 0 0
    (.app [rTy] p _ rTy (boolAt 0) 0 0
      (weakenUnder [] [rTy] (Γ := []) wp (wt_lc wp))
      (.bvar [rTy] 0 rTy 0 rfl))

variable (hw : ∀ W : NeVar, ∃ x, tdPred I p rTy wp W x) (hr : tdOld name p vs rTy)

/-- `(λa. abs (rep a)) = (λa. a)` in the extension, at every assignment. -/
theorem typeDef_absRep (V : NeVar)
    (φ : (n : OTName) → (ty : HolType) →
      semTy V.1 (tdInterp I name p vs rTy wp hw hr).op ty) :
    holds ((tdInterp I name p vs rTy wp hw hr).at V φ)
      (wtSemEq (wtAbsRepL name absN repN p vs rTy) (wtAbsRepR name p vs)) () := by
  unfold holds
  erw [denote_semEq]
  funext a
  simp only [wtAbsRepL, wtAbsRepR, denote, tdAbsC, tdRepC]
  show (tdConst I name p vs rTy wp hw hr V absN (.abs name (.def p vs))
      (arrowAt 0 rTy (tdTy name p vs)) :
      semTy V.1 (tdOp I name p vs rTy wp) rTy →
        semTy V.1 (tdOp I name p vs rTy wp) (tdTy name p vs))
    ((tdConst I name p vs rTy wp hw hr V repN (.rep name (.def p vs))
      (arrowAt 0 (tdTy name p vs) rTy) :
      semTy V.1 (tdOp I name p vs rTy wp) (tdTy name p vs) →
        semTy V.1 (tdOp I name p vs rTy wp) rTy) a) = a
  rw [tdConst_abs, tdConst_rep]
  exact cast_abs_rep (tdOld_carrier I name p vs rTy wp V rTy hr).symm
    (tdTy_carrier I name p vs rTy wp V).symm
    (tdAbs I p vs rTy wp hw V) typeOpRep (typeOp_absRep _ _) _ _ a

/-- The predicate has the same value in the extension at `V` as in `I` with
`vs` bound to their carriers at `V`. -/
theorem tdPred_heq (hloc : I.Local)
    (hp : leafAll (fun _ _ ty => tdOld name p vs ty) (fun _ _ => False)
      (tdOld name p vs) p)
    (V : NeVar)
    (φ : (n : OTName) → (ty : HolType) →
      semTy V.1 (tdInterp I name p vs rTy wp hw hr).op ty) :
    HEq (denote ((tdInterp I name p vs rTy wp hw hr).at V φ) (Γ := []) () wp)
      (tdPred I p rTy wp (tdBind vs V)) := by
  have h := denote_heq ((tdInterp I name p vs rTy wp hw hr).at V φ)
    (I.dflt (tdBind vs V)) (tdOld name p vs)
    (fun ty hty => tdOld_carrier I name p vs rTy wp V ty hty)
    (tdOld_arrow name p vs) wp
    (leafAll_mono
      (fun n pr ty hty => ⟨hty, by
        show HEq (tdConst I name p vs rTy wp hw hr V n pr ty)
          (I.const (tdBind vs V) n pr ty)
        unfold tdConst
        rw [dite_eq_left hty.1]
        exact (cast_heq _ _).trans
          (hloc V (tdBind vs V) n pr ty
            (tyVarsAll_mono (fun m hm => (bindV_map V.1 vs m hm).symm) ty hty.2))⟩)
      (fun _ _ hf => hf.elim) (fun _ hty => hty) p hp)
    (by intro x hx; cases hx) () () trivial
  exact h.2

/-- `(λr. rep (abs r) = r) = (λr. p r)` in the extension, at every assignment. -/
theorem typeDef_repAbs (hloc : I.Local)
    (hp : leafAll (fun _ _ ty => tdOld name p vs ty) (fun _ _ => False)
      (tdOld name p vs) p)
    (V : NeVar)
    (φ : (n : OTName) → (ty : HolType) →
      semTy V.1 (tdInterp I name p vs rTy wp hw hr).op ty) :
    holds ((tdInterp I name p vs rTy wp hw hr).at V φ)
      (wtSemEq (wtRepAbsL name absN repN p vs rTy) (wtRepAbsR p rTy wp)) () := by
  unfold holds
  erw [denote_semEq]
  funext r
  simp only [wtRepAbsL, wtRepAbsR, denote]
  rw [denote_semEq]
  have hweak := denote_weakenUnder ((tdInterp I name p vs rTy wp hw hr).at V φ)
    [] [rTy] [] wp (wt_lc wp) () (envWith rTy r ()) ()
  simp only [envAppend_nil] at hweak
  simp only [denote]
  erw [hweak]
  show ((tdConst I name p vs rTy wp hw hr V repN (.rep name (.def p vs))
      (arrowAt 0 (tdTy name p vs) rTy) :
      semTy V.1 (tdOp I name p vs rTy wp) (tdTy name p vs) →
        semTy V.1 (tdOp I name p vs rTy wp) rTy)
    ((tdConst I name p vs rTy wp hw hr V absN (.abs name (.def p vs))
      (arrowAt 0 rTy (tdTy name p vs)) :
      semTy V.1 (tdOp I name p vs rTy wp) rTy →
        semTy V.1 (tdOp I name p vs rTy wp) (tdTy name p vs)) r) = r) = _
  rw [tdConst_abs, tdConst_rep]
  exact cast_rep_abs (tdOld_carrier I name p vs rTy wp V rTy hr).symm
    (tdTy_carrier I name p vs rTy wp V).symm
    (tdAbs I p vs rTy wp hw V) typeOpRep (tdPred I p rTy wp (tdBind vs V)) _
    (tdPred_heq I name p vs rTy wp hw hr hloc hp V φ)
    (typeOp_repAbs _ _) _ _ r

end TypeDefThms

/-!
## The hypotheses, from the syntax

A type's provenance contains the defining predicate, so the predicate is
strictly smaller than any type built from the new operator and cannot mention
it. What remains is what `defineTypeOp` checks: the predicate has no free
variables, and its type variables are the listed ones.
-/

theorem leafAll_and {pc pc' : OTName → CProv → HolType → Prop}
    {pf pf' : OTName → HolType → Prop} {pt pt' : HolType → Prop} :
    (t : Term) → leafAll pc pf pt t → leafAll pc' pf' pt' t →
      leafAll (fun n p ty => pc n p ty ∧ pc' n p ty) (fun n ty => pf n ty ∧ pf' n ty)
        (fun ty => pt ty ∧ pt' ty) t
  | .mk _ (.const _ _ _), h, h' => ⟨h, h'⟩
  | .mk _ (.fvar _ _), h, h' => ⟨h, h'⟩
  | .mk _ (.bvar _ _), _, _ => trivial
  | .mk _ (.app f a _), h, h' => ⟨leafAll_and f h.1 h'.1, leafAll_and a h.2 h'.2⟩
  | .mk _ (.abs _ body _), h, h' => ⟨⟨h.1, h'.1⟩, leafAll_and body h.2 h'.2⟩

mutual
theorem tyAvoid_of_size (name : OTName) (prov : TyProv) :
    (t : HolType) → sizeOf t ≤ sizeOf prov → tyAvoid name prov t
  | .mk _ (.var _), _ => trivial
  | .mk i (.op n pr args), h => by
    simp only [tyAvoid]
    have hsz : sizeOf (HolType.mk i (.op n pr args)) =
        1 + sizeOf i + (1 + sizeOf n + sizeOf pr + sizeOf args) := by simp
    refine ⟨?_, tyAvoidList_of_size name prov args (by omega)⟩
    intro hc
    have hpr := hc.2
    subst hpr
    omega

theorem tyAvoidList_of_size (name : OTName) (prov : TyProv) :
    (ts : List HolType) → sizeOf ts ≤ sizeOf prov → tyAvoidList name prov ts
  | [], _ => trivial
  | t :: ts, h => by
    have hsz : sizeOf (t :: ts) = 1 + sizeOf t + sizeOf ts := by simp
    exact ⟨tyAvoid_of_size name prov t (by omega), tyAvoidList_of_size name prov ts (by omega)⟩
end

/-- Every type at a leaf or binder of a term is smaller than the term. -/
theorem leafAll_size (N : Nat) : (t : Term) → sizeOf t ≤ N →
    leafAll (fun _ _ ty => sizeOf ty < N) (fun _ ty => sizeOf ty < N)
      (fun ty => sizeOf ty < N) t
  | .mk i (.const n p ty), h => by
    have : sizeOf (Term.mk i (.const n p ty)) =
        1 + sizeOf i + (1 + sizeOf n + sizeOf p + sizeOf ty) := by simp
    simp only [leafAll]
    omega
  | .mk i (.fvar n ty), h => by
    have : sizeOf (Term.mk i (.fvar n ty)) = 1 + sizeOf i + (1 + sizeOf n + sizeOf ty) := by
      simp
    simp only [leafAll]
    omega
  | .mk _ (.bvar _ _), _ => trivial
  | .mk i (.app f a ty), h => by
    have : sizeOf (Term.mk i (.app f a ty)) =
        1 + sizeOf i + (1 + sizeOf f + sizeOf a + sizeOf ty) := by simp
    exact ⟨leafAll_size N f (by omega), leafAll_size N a (by omega)⟩
  | .mk i (.abs bty body ty), h => by
    have : sizeOf (Term.mk i (.abs bty body ty)) =
        1 + sizeOf i + (1 + sizeOf bty + sizeOf body + sizeOf ty) := by simp
    exact ⟨by omega, leafAll_size N body (by omega)⟩

/-- A well-typed term's type is recorded in the term, so it is smaller. -/
theorem wt_size : {Γ : List HolType} → {t : Term} → {ty : HolType} → Wt Γ t ty →
    sizeOf ty < sizeOf t
  | _, _, _, .bvar _ _ _ _ _ => by simp; omega
  | _, _, _, .fvar _ _ _ _ => by simp; omega
  | _, _, _, .const _ _ _ _ _ => by simp; omega
  | _, _, _, .app _ _ _ _ _ _ _ _ _ => by simp; omega
  | _, _, _, .abs _ _ _ _ _ _ _ => by simp; omega

/-- The type variables of a well-typed term's type are among those of its
leaves, binders and context. -/
theorem wt_tyVars (P : String → Prop) :
    {Γ : List HolType} → {t : Term} → {ty : HolType} → Wt Γ t ty →
    leafAll (fun _ _ ty => tyVarsAll P ty) (fun _ ty => tyVarsAll P ty) (tyVarsAll P) t →
    (∀ x, x ∈ Γ → tyVarsAll P x) → tyVarsAll P ty
  | _, _, _, .bvar _ _ ty _ h, _, hΓ => hΓ ty (List.mem_of_getElem? h)
  | _, _, _, .fvar _ _ _ _, hl, _ => hl
  | _, _, _, .const _ _ _ _ _, hl, _ => hl
  | _, _, _, .app _ _ _ _ _ _ _ wf _, hl, hΓ => by
    have hf := wt_tyVars P wf hl.1 hΓ
    simp only [arrowAt, tyVarsAll, tyVarsAllList] at hf
    exact hf.2.1
  | _, _, _, .abs _ _ _ _ _ _ wb, hl, hΓ => by
    have hb := wt_tyVars P wb hl.2 (by
      intro x hx
      cases hx with
      | head => exact hl.1
      | tail _ hx => exact hΓ x hx)
    simp only [arrowAt, tyVarsAll, tyVarsAllList]
    exact ⟨hl.1, hb, trivial⟩

section TypeDefSyntax

variable (I : Interp) (name absN repN : OTName) (p : Term) (vs : List String) (rTy : HolType)
  (wp : Wt [] p (arrowAt 0 rTy (boolAt 0)))

/-- No free variable occurs in the term. -/
def closedTm (t : Term) : Prop :=
  leafAll (fun _ _ _ => True) (fun _ _ => False) (fun _ => True) t

/-- Every type variable at a leaf or binder of the term is in `vs`. -/
def tyVarsIn (vs : List String) (t : Term) : Prop :=
  leafAll (fun _ _ ty => tyVarsAll (fun n => n ∈ vs) ty)
    (fun _ ty => tyVarsAll (fun n => n ∈ vs) ty) (tyVarsAll (fun n => n ∈ vs)) t

include wp in
theorem tdOld_rTy (hv : tyVarsIn vs p) : tdOld name p vs rTy := by
  have hsz := wt_size wp
  have hav : tyAvoid name (TyProv.def p vs) (arrowAt 0 rTy (boolAt 0)) :=
    tyAvoid_of_size name _ _ (by
      have : sizeOf (TyProv.def p vs) = 1 + sizeOf p + sizeOf vs := by simp
      omega)
  have hvar := wt_tyVars (fun n => n ∈ vs) wp hv (by intro x hx; cases hx)
  simp only [arrowAt, tyAvoid, tyAvoidList] at hav
  simp only [arrowAt, tyVarsAll, tyVarsAllList] at hvar
  exact ⟨hav.2.1, hvar.1⟩

theorem tdOld_leaves (hc : closedTm p) (hv : tyVarsIn vs p) :
    leafAll (fun _ _ ty => tdOld name p vs ty) (fun _ _ => False) (tdOld name p vs) p := by
  have hsize := leafAll_size (sizeOf p) p (Nat.le_refl _)
  have hav : ∀ ty, sizeOf ty < sizeOf p → tyAvoid name (TyProv.def p vs) ty := by
    intro ty hty
    exact tyAvoid_of_size name _ ty (by
      have : sizeOf (TyProv.def p vs) = 1 + sizeOf p + sizeOf vs := by simp
      omega)
  exact leafAll_mono
    (fun _ _ ty h => ⟨hav ty h.1.2, h.2⟩)
    (fun _ _ h => h.1.1.elim)
    (fun ty h => ⟨hav ty h.1.2, h.2⟩) p
    (leafAll_and p (leafAll_and p hc hsize) hv)

variable (hw : ∀ W : NeVar, ∃ x, tdPred I p rTy wp W x)

/-- The extension by a type defined from a closed predicate whose type
variables are `vs`. -/
noncomputable def typeDefInterp (hv : tyVarsIn vs p) : Interp :=
  tdInterp I name p vs rTy wp hw (tdOld_rTy name p vs rTy wp hv)

theorem typeDefInterp_absRep (hv : tyVarsIn vs p) (V : NeVar)
    (φ : (n : OTName) → (ty : HolType) →
      semTy V.1 (typeDefInterp I name p vs rTy wp hw hv).op ty) :
    holds ((typeDefInterp I name p vs rTy wp hw hv).at V φ)
      (wtSemEq (wtAbsRepL name absN repN p vs rTy) (wtAbsRepR name p vs)) () :=
  typeDef_absRep I name absN repN p vs rTy wp hw _ V φ

theorem typeDefInterp_repAbs (hloc : I.Local) (hc : closedTm p) (hv : tyVarsIn vs p)
    (V : NeVar)
    (φ : (n : OTName) → (ty : HolType) →
      semTy V.1 (typeDefInterp I name p vs rTy wp hw hv).op ty) :
    holds ((typeDefInterp I name p vs rTy wp hw hv).at V φ)
      (wtSemEq (wtRepAbsL name absN repN p vs rTy) (wtRepAbsR p rTy wp)) () :=
  typeDef_repAbs I name absN repN p vs rTy wp hw _ hloc
    (tdOld_leaves name p vs hc hv) V φ

end TypeDefSyntax

/-!
## The extension is local

So a second type can be defined on top of the first.
-/

theorem tyVarsAllList_tvars (P : String → Prop) :
    (vs : List String) → tyVarsAllList P (tvars vs) → ∀ v, v ∈ vs → P v
  | [], _, _, hv => by cases hv
  | _ :: vs, h, v, hv => by
    simp only [tvars, List.map, tyVarsAllList, tyVarsAll] at h
    cases hv with
    | head => exact h.1
    | tail _ hv => exact tyVarsAllList_tvars P vs h.2 v hv

theorem tdBind_congr (vs : List String) (V V' : NeVar)
    (h : ∀ v, v ∈ vs → V.1 v = V'.1 v) : tdBind vs V = tdBind vs V' := by
  have hm : vs.map V.1 = vs.map V'.1 := List.map_congr_left h
  unfold tdBind
  exact Subtype.ext (by simp only [hm])

section TypeDefLocal

variable (I : Interp) (name : OTName) (p : Term) (vs : List String) (rTy : HolType)
  (wp : Wt [] p (arrowAt 0 rTy (boolAt 0)))
  (hw : ∀ W : NeVar, ∃ x, tdPred I p rTy wp W x) (hr : tdOld name p vs rTy)

theorem tdInterp_local (hloc : I.Local) : (tdInterp I name p vs rTy wp hw hr).Local := by
  intro V V' n pr ty hty
  show HEq (tdConst I name p vs rTy wp hw hr V n pr ty)
    (tdConst I name p vs rTy wp hw hr V' n pr ty)
  have habs : ∀ W W' : NeVar, W = W' →
      HEq (typeOpAbs (Classical.choose (hw W)) (Classical.choose_spec (hw W)))
        (typeOpAbs (Classical.choose (hw W')) (Classical.choose_spec (hw W'))) := by
    intro W W' h
    subst h
    rfl
  have hrep : ∀ W W' : NeVar, W = W' →
      HEq (typeOpRep (P := tdPred I p rTy wp W)) (typeOpRep (P := tdPred I p rTy wp W')) := by
    intro W W' h
    subst h
    rfl
  by_cases h : tyAvoid name (TyProv.def p vs) ty
  · unfold tdConst
    rw [dite_eq_left h, dite_eq_left h]
    exact (cast_heq _ _).trans ((hloc V V' n pr ty hty).trans (cast_heq _ _).symm)
  · by_cases h1 : pr = CProv.abs name (TyProv.def p vs) ∧ ty = arrowAt 0 rTy (tdTy name p vs)
    · obtain ⟨rfl, rfl⟩ := h1
      rw [tdConst_abs, tdConst_abs]
      simp only [arrowAt, tdTy, tyVarsAll, tyVarsAllList] at hty
      have hB := tdBind_congr vs V V' (tyVarsAllList_tvars _ vs hty.2.1)
      exact (cast_heq _ _).trans ((habs _ _ hB).trans (cast_heq _ _).symm)
    · by_cases h2 : pr = CProv.rep name (TyProv.def p vs) ∧
          ty = arrowAt 0 (tdTy name p vs) rTy
      · obtain ⟨rfl, rfl⟩ := h2
        rw [tdConst_rep, tdConst_rep]
        simp only [arrowAt, tdTy, tyVarsAll, tyVarsAllList] at hty
        have hB := tdBind_congr vs V V' (tyVarsAllList_tvars _ vs hty.1)
        exact (cast_heq _ _).trans ((hrep _ _ hB).trans (cast_heq _ _).symm)
      · unfold tdConst
        rw [dite_eq_right h, dite_eq_right h1, dite_eq_right h2,
          dite_eq_right h, dite_eq_right h1, dite_eq_right h2]
        exact stdConst_local V V' _ _ n pr ty hty

end TypeDefLocal

end PanZk.HolMeta
