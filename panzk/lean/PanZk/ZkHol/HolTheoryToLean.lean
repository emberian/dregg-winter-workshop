-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkHol.HolToLean
import PanZk.HolMeta.DefModel

/-!
# HOL theories with type operators, constants, axioms and definitions, in the Lean kernel

`HolToLean.deriv_to_lean` takes a class of valuations in which a theory's axioms hold. This file gives the class of a `Theory`, which has three lists.

* `ops`: a type operator and the expression that it is.
* `consts`: a constant with an expression for it. At the instance of its generic type by `σ`, the expression is applied to the types that `σ` gives some of the type
  variables, and to elements of some of them (HOL's types all have one, and `@` needs it).
* `defs`: a constant `c` that HOL defines by `c = t`. It reads as the translation of `t` at the instance: a definition is unfolded, and the environment
  needs no declaration for it.

`theoryClass` is the class of the valuations that agree with the lists; it is closed under the kernel's three moves because an instance of an instance is an instance.
`theory_to_lean`: a derivation from the definitions and from axioms that hold in the class (`AxHolds`) gives a proof term of the translated sequent. A theorem of the
Lean environment is a way to have `AxHolds`: `PanZk.ZkHol.HolBase` has HOL's base this way. `withDefs_agrees`: a valuation for the operators and constants extends to
one for any list of definitions in which each speaks of earlier ones only (`DefsOk`), so the class is never empty for want of a reading of the definitions.
-/

namespace PanZk.ZkHol.HolToLean

open PanZk.OpenTheory
open PanZk.HolMeta
open PanZk.ZkLean

set_option autoImplicit false

/-! ## The instance at which a constant stands -/

mutual
/-- What stands in `t` where the variable `s` stands in `pat`. -/
def pick (s : String) : HolType → HolType → Option HolType
  | .mk _ (.var v), t => if s = v then some t else none
  | .mk _ (.op _ _ as), .mk _ (.op _ _ bs) => pickList s as bs
  | _, _ => none
def pickList (s : String) : List HolType → List HolType → Option HolType
  | a :: as, b :: bs => (pick s a b).or (pickList s as bs)
  | _, _ => none
end

mutual
def occ (s : String) : HolType → Bool
  | .mk _ (.var v) => decide (s = v)
  | .mk _ (.op _ _ as) => occList s as
def occList (s : String) : List HolType → Bool
  | [] => false
  | a :: as => occ s a || occList s as
end

mutual
theorem pick_tySubst (s : String) (σ : String → HolType) : (t : HolType) → pick s t (tySubst σ t) = if occ s t then some (σ s) else none
  | .mk _ (.var v) => by
    simp only [pick, occ, tySubst, decide_eq_true_eq]
    split
    · rename_i h; rw [h]
    · rfl
  | .mk _ (.op _ _ as) => by
    simp only [pick, occ, tySubst, pickList_tySubst s σ as]
    by_cases h : occList s as = true <;> simp [h]
theorem pickList_tySubst (s : String) (σ : String → HolType) :
    (ts : List HolType) → pickList s ts (tySubstList σ ts) = if occList s ts then some (σ s) else none
  | [] => rfl
  | a :: as => by
    simp only [pickList, occList, tySubstList, pick_tySubst s σ a, pickList_tySubst s σ as]
    by_cases h : occ s a = true <;> simp [h]
end

/-- The instance by which `gty` becomes `ty`, if one does. -/
def instOf (gty ty : HolType) : String → HolType := fun s => (pick s gty ty).getD (boolAt 0)

theorem instOf_tySubst {gty : HolType} {s : String} (h : occ s gty = true) (σ : String → HolType) :
    instOf gty (tySubst σ gty) s = σ s := by
  simp [instOf, pick_tySubst, h]

mutual
theorem tyVarsAll_occ {P : String → Prop} : (t : HolType) → (∀ s, occ s t = true → P s) → tyVarsAll P t
  | .mk _ (.var v), h => h v (by simp [occ])
  | .mk _ (.op _ _ as), h => tyVarsAllList_occ as h
theorem tyVarsAllList_occ {P : String → Prop} : (ts : List HolType) → (∀ s, occList s ts = true → P s) → tyVarsAllList P ts
  | [], _ => trivial
  | a :: as, h => ⟨tyVarsAll_occ a fun s hs => h s (by simp [occList, hs]), tyVarsAllList_occ as fun s hs => h s (by simp [occList, hs])⟩
end

theorem tySubst_instOf (gty : HolType) (σ : String → HolType) : tySubst (instOf gty (tySubst σ gty)) gty = tySubst σ gty :=
  tySubst_agree gty (tyVarsAll_occ gty fun _ h => instOf_tySubst h σ)

/-! ## Theories -/

/-- A type operator with `arity` arguments and the expression that it is. -/
structure OpDef where
  name : OTName
  arity : Nat
  e : Expr

/-- A constant of generic type `gty` and what it stands for: `e`, applied to the types of the variables `vs` and then to
elements of those of `ws`. -/
structure ConstDef where
  name : OTName
  prov : CProv := .undef
  gty : HolType
  vs : List String := []
  ws : List String := []
  e : Expr

/-- The meaning at the instance `σ`, with `wit` an element of each type. -/
def ConstDef.at (d : ConstDef) (V : Val) (wit : HolType → Expr) (σ : String → HolType) : Expr :=
  (d.ws.map fun w => wit (σ w)).foldl .app ((d.vs.map fun v => trTy V (σ v)).foldl .app d.e)

/-- A constant that HOL defines as `body`, a closed term of type `ty` with no type variable but those of `ty`. -/
structure HolDef where
  name : OTName
  ty : HolType
  body : Term

/-- The conditions under which HOL's kernel makes the definition, other than on the names. -/
structure HolDef.Ok (d : HolDef) : Prop where
  typed : Nonempty (Wt [] d.body d.ty)
  closed : closedTm d.body
  vars : leafAll (fun _ _ ty => ∀ s, occ s ty = true → occ s d.ty = true) (fun _ ty => ∀ s, occ s ty = true → occ s d.ty = true)
    (fun ty => ∀ s, occ s ty = true → occ s d.ty = true) d.body
  /-- The numbers in the types and terms are erased, as they are in every term decoded from an arena. -/
  ids : tySubst σ0 d.ty = d.ty ∧ tmTySubst σ0 d.body = d.body

/-- The defining equation. -/
def HolDef.ax (d : HolDef) : Term := semEqTerm (.mk 0 (.const d.name .undef d.ty)) d.body d.ty

structure Theory where
  ops : List OpDef
  consts : List ConstDef
  defs : List HolDef := []

/-- No constant of the theory is primitive equality, which the translation reads by itself, and its definitions are HOL's. -/
structure Theory.Ok (S : Theory) : Prop where
  noEq : ∀ d ∈ S.consts, d.name ≠ eqName ∨ d.prov ≠ .undef
  defEq : ∀ d ∈ S.defs, d.name ≠ eqName
  defOk : ∀ d ∈ S.defs, d.Ok

/-- An element of every type. -/
structure Witness (T : TCtx) (V : Val) (b : Nat) (Γ : LCtx) (wit : HolType → Expr) : Prop where
  clean : ∀ t, Clean b (wit t)
  typed : ∀ t Γ', Ext Γ Γ' → HasType T Γ' (wit t) (trTy V t)

/-- `V` reads every operator of `S`, and every instance of every constant, as `S` says. -/
structure Agrees (K : Kit) (S : Theory) (V : Val) (wit : HolType → Expr) : Prop where
  ops : ∀ o ∈ S.ops, V.op o.name .undef o.arity = o.e
  consts : ∀ d ∈ S.consts, ∀ σ, V.cn d.name d.prov (tySubst σ d.gty) = d.at V wit σ
  defs : ∀ d ∈ S.defs, ∀ σ, V.cn d.name .undef (tySubst σ d.ty) = trTm K V [] 0 (tmTySubst σ d.body)

variable {K : Kit} {T : TCtx}

theorem ConstDef.at_congr (d : ConstDef) {V V' : Val} (htv : V.tv = V'.tv) (hop : V.op = V'.op) (wit : HolType → Expr)
    (σ : String → HolType) : d.at V wit σ = d.at V' wit σ := by
  simp only [ConstDef.at, trTy_congr htv hop]

theorem trConst_ne (V : Val) {n : OTName} {p : CProv} (h : n ≠ eqName ∨ p ≠ .undef) (ty : HolType) :
    trConst K V n p ty = V.cn n p ty := by
  have : eqHead? n p ty = none := by
    unfold eqHead?
    split
    · rcases h with h | h
      · rw [ite_eq_right h]
      · exact absurd rfl h
    · rfl
  simp only [trConst, this]

theorem trConst_def {S : Theory} (hS : S.Ok) {d : ConstDef} (hd : d ∈ S.consts) (V : Val) (ty : HolType) :
    trConst K V d.name d.prov ty = V.cn d.name d.prov ty := trConst_ne V (hS.noEq d hd) ty

theorem tmTySubst_comp (σ τ : String → HolType) : (t : Term) → tmTySubst τ (tmTySubst σ t) = tmTySubst (tyComp σ τ) t
  | .mk _ (.bvar _ _) => by simp only [tmTySubst, tySubst_comp]
  | .mk _ (.fvar _ _) => by simp only [tmTySubst, tySubst_comp]
  | .mk _ (.const _ _ _) => by simp only [tmTySubst, tySubst_comp]
  | .mk _ (.app f a _) => by simp only [tmTySubst, tySubst_comp, tmTySubst_comp σ τ f, tmTySubst_comp σ τ a]
  | .mk _ (.abs _ x _) => by simp only [tmTySubst, tySubst_comp, tmTySubst_comp σ τ x]

theorem fvSubst_closed (θ : FvMap) : (t : Term) → closedTm t → fvSubst θ t = t
  | .mk _ (.bvar _ _), _ => rfl
  | .mk _ (.fvar _ _), h => h.elim
  | .mk _ (.const _ _ _), _ => rfl
  | .mk _ (.app f a _), h => by simp only [fvSubst, fvSubst_closed θ f h.1, fvSubst_closed θ a h.2]
  | .mk _ (.abs _ x _), h => by simp only [fvSubst, fvSubst_closed θ x h.2]

theorem fvFree_of_closed {n : OTName} {ty : HolType} {t : Term} (h : closedTm t) : fvFree n ty t :=
  leafAll_mono (fun _ _ _ h => h) (fun _ _ h => h.elim) (fun _ h => h) t h

/-- The valuations that agree with `S`. -/
def theoryClass (hK : K.Ok T) (S : Theory) (hS : S.Ok) : VClass K T where
  mem V b Γ := V.Ok T b Γ ∧ ∃ wit, Witness T V b Γ wit ∧ Agrees K S V wit
  ok h := h.1
  mono := fun ⟨h, wit, w, a⟩ hb hΓ =>
    ⟨h.mono hb hΓ, wit, ⟨fun t => (w.clean t).mono hb, fun t Γ' h' => w.typed t Γ' (hΓ.trans h')⟩, a⟩
  inst := fun {V b Γ} ⟨h, wit, w, a⟩ σ => by
    refine ⟨h.inst hK σ, fun t => wit (tySubst σ t), ⟨fun t => w.clean _, fun t Γ' h' => ?_⟩, a.ops, fun d hd τ => ?_, fun d hd τ => ?_⟩
    · rw [trTy_inst]; exact w.typed _ Γ' h'
    · show trConst K V d.name d.prov (tySubst σ (tySubst τ d.gty)) = _
      rw [trConst_def hS hd, tySubst_comp, a.consts d hd]
      simp only [ConstDef.at, trTy_inst]; rfl
    · show trConst K V d.name .undef (tySubst σ (tySubst τ d.ty)) = _
      rw [trConst_ne V (.inl (hS.defEq d hd)), tySubst_comp, a.defs d hd, trTm_inst, tmTySubst_comp]
  sub := fun {V b Γ} ⟨h, wit, w, a⟩ θ =>
    ⟨h.sub hK θ, wit, ⟨w.clean, fun t Γ' h' => by rw [trTy_congr (V := V.sub K θ) (V' := V) rfl rfl]; exact w.typed t Γ' h'⟩,
      a.ops, fun d hd σ => (a.consts d hd σ).trans (d.at_congr (V := V) (V' := V.sub K θ) rfl rfl wit σ), fun d hd σ => by
        rw [trTm_sub, fvSubst_closed θ _ (closedTm_inst σ _ (hS.defOk d hd).closed)]; exact a.defs d hd σ⟩
  upd := fun {V b Γ} ⟨h, wit, w, a⟩ n ty x hx hf =>
    ⟨h.upd n ty hx hf, wit,
      ⟨fun t => (w.clean t).mono (by omega), fun t Γ' h' => by
        rw [trTy_congr (V := V.upd n ty x) (V' := V) rfl rfl]; exact w.typed t Γ' ((Ext.push hf _).trans h')⟩,
      a.ops, fun d hd σ => (a.consts d hd σ).trans (d.at_congr (V := V) (V' := V.upd n ty x) rfl rfl wit σ), fun d hd σ => by
        rw [trTm_upd K V n ty x [] _ 0 (fvFree_of_closed (closedTm_inst σ _ (hS.defOk d hd).closed))]; exact a.defs d hd σ⟩

/-- The axiom `hs ⊢ c` holds under every valuation that agrees with `S`. -/
def AxHolds (K : Kit) (T : TCtx) (S : Theory) (hs : List Term) (c : Term) : Prop :=
  ∀ V b Γ wit, V.Ok T b Γ → Witness T V b Γ wit → Agrees K S V wit → SeqInh K T V Γ hs c

/-- A definition's equation holds: its two sides have one translation. -/
theorem HolDef.holds (hK : K.Ok T) {S : Theory} (hS : S.Ok) {d : HolDef} (hd : d ∈ S.defs) : AxHolds K T S [] d.ax := by
  have hid := (hS.defOk d hd).ids
  intro V b Γ wit hV _ a _ Γ' hΓ
  obtain ⟨w⟩ := (hS.defOk d hd).typed
  have hV' := hV.mono (Nat.le_refl b) hΓ
  have e : trTm K V [] 0 (.mk 0 (.const d.name .undef d.ty)) = trTm K V [] 0 d.body := by
    have := a.defs d hd σ0
    rw [hid.1, hid.2] at this
    simp only [trTm]
    rw [trConst_ne V (.inl (hS.defEq d hd)), this]
  simp only [HolDef.ax]
  rw [trTm_semEq, e]
  exact ⟨_, refl_proof hK (hV'.tyC d.ty) (clean_closed hK hV' d.body) (trTy_hasType d.ty hV') (closed_hasType hK hV' w)⟩

theorem axHolds_class (hK : K.Ok T) {S : Theory} (hS : S.Ok) {axs : List (List Term × Term)}
    (hax : ∀ hs c, (hs, c) ∈ axs → AxHolds K T S hs c) :
    ∀ V b Γ, (theoryClass hK S hS).mem V b Γ → ∀ hs c, (hs, c) ∈ axs → SeqInh K T V Γ hs c :=
  fun V b Γ hV hs c m =>
    let ⟨h, wit, w, a⟩ : V.Ok T b Γ ∧ ∃ wit, Witness T V b Γ wit ∧ Agrees K S V wit := hV
    hax hs c m V b Γ wit h w a

/-- **A theorem of a HOL theory is a theorem of the Lean kernel**, read with the meanings that `S` gives the names. -/
theorem theory_to_lean (hK : K.Ok T) {S : Theory} (hS : S.Ok) {axs : List (List Term × Term)}
    (hax : ∀ hs c, (hs, c) ∈ axs → AxHolds K T S hs c) {hs : List Term} {c : Term} (d : Deriv axs hs c) {V : Val} {b : Nat}
    {Γ : LCtx} {wit : HolType → Expr} (hV : V.Ok T b Γ) (w : Witness T V b Γ wit) (a : Agrees K S V wit) :
    ∃ p, HasType T Γ p (trSeq K V hs c) :=
  deriv_to_lean_seq hK (theoryClass hK S hS) (axHolds_class hK hS hax) d (show _ ∧ _ from ⟨hV, wit, w, a⟩)

/-! ## Reading the definitions, one after the other -/

/-- Whether the constant is one that the article does not define. -/
def isUndef : CProv → Bool
  | .undef => true
  | _ => false

theorem isUndef_iff {p : CProv} : isUndef p = true ↔ p = .undef := by cases p <;> simp [isUndef]

/-- `A` with the constant of `d` read as `d` says and every other name as before. -/
def withDef (K : Kit) (A : Carriers) (d : HolDef) : Carriers :=
  { A with cn := fun n p ty =>
      if n = d.name ∧ isUndef p = true ∧ tySubst (instOf d.ty ty) d.ty = ty then some (trTm K A.val [] 0 (tmTySubst (instOf d.ty ty) d.body))
      else A.cn n p ty }

/-- The first of the list is defined first. -/
def withDefs (K : Kit) (A : Carriers) : List HolDef → Carriers
  | [] => A
  | d :: ds => withDefs K (withDef K A d) ds

/-- The constant `n` does not occur in the term. -/
def noConst (n : OTName) (t : Term) : Prop := leafAll (fun m p _ => ¬ (m = n ∧ p = .undef)) (fun _ _ => True) (fun _ => True) t

/-- `ds` can be made one after the other, after definitions of the constants `old`: a constant is not defined twice, nor after it was used. `used` are the terms
that must not change their meaning. -/
def DefsOk : List OTName → List Term → List HolDef → Prop
  | _, _, [] => True
  | old, used, d :: ds => d.Ok ∧ d.name ≠ eqName ∧ d.name ∉ old ∧ (∀ t ∈ used, noConst d.name t) ∧ noConst d.name d.body ∧
      DefsOk (d.name :: old) (d.body :: used) ds

theorem withDef_tys (A : Carriers) (d : HolDef) : (withDef K A d).tys = A.tys := rfl

mutual
theorem withDef_wit (A : Carriers) (d : HolDef) : (t : HolType) → (withDef K A d).wit t = A.wit t
  | .mk _ (.var _) => rfl
  | .mk _ (.op _ _ args) => by
    unfold Carriers.wit
    split
    · rfl
    · rename_i a b
      simp only [withDef_wit A d b, withDef_tys]; rfl
    · rfl
end

theorem withDef_ok (hK : K.Ok T) {A : Carriers} {b : Nat} {Γ : LCtx} (hA : A.Ok T b Γ) {d : HolDef} (hd : d.Ok) : (withDef K A d).Ok T b Γ := by
  have hV := Carriers.val_ok hA
  obtain ⟨w⟩ := hd.typed
  refine ⟨hA.tvC, hA.twC, hA.opC, hA.owC, ?_, hA.fvC, hA.tvT, hA.twT, hA.opT, hA.owT, ?_, hA.fvT⟩
  · intro n p ty e h
    simp only [withDef] at h
    split at h
    · cases h; exact clean_closed hK hV _
    · exact hA.cnC n p ty e h
  · intro n p ty e h Γ' hΓ
    simp only [withDef] at h
    split at h
    · rename_i c
      cases h
      have := closed_hasType hK (hV.mono (Nat.le_refl b) hΓ) (instWt (instOf d.ty ty) w)
      rw [c.2.2] at this
      rwa [trTy_congr (V := (withDef K A d).tys) (V' := A.val) rfl rfl]
    · exact hA.cnT n p ty e h Γ' hΓ

theorem withDef_cn (A : Carriers) (d : HolDef) {n : OTName} {p : CProv} (h : ¬ (n = d.name ∧ p = .undef)) (ty : HolType) :
    (withDef K A d).val.cn n p ty = A.val.cn n p ty := by
  have : ¬ (n = d.name ∧ isUndef p = true ∧ tySubst (instOf d.ty ty) d.ty = ty) := fun c => h ⟨c.1, isUndef_iff.mp c.2.1⟩
  simp only [Carriers.val, withDef, ite_eq_right this]
  exact congrArg _ (withDef_wit A d ty)

/-- A term without the constant keeps its translation. -/
theorem trTm_withDef (A : Carriers) (d : HolDef) (ρ : List Expr) : (t : Term) → (k : Nat) → noConst d.name t →
    trTm K (withDef K A d).val ρ k t = trTm K A.val ρ k t
  | .mk _ (.bvar _ _), _, _ => rfl
  | .mk _ (.fvar n ty), _, _ => by
    show (A.fv n ty).getD ((withDef K A d).wit ty) = (A.fv n ty).getD (A.wit ty)
    rw [withDef_wit]
  | .mk _ (.const n p ty), _, h => by
    simp only [trTm, trConst]
    split
    · rw [trTy_congr (V := (withDef K A d).val) (V' := A.val) rfl rfl]
    · exact withDef_cn A d h ty
  | .mk _ (.app f a _), k, h => by simp only [trTm, trTm_withDef A d ρ f k h.1, trTm_withDef A d ρ a k h.2]
  | .mk _ (.abs bty x _), k, h => by
    simp only [trTm, trTm_withDef A d ρ x (k + 1) h.2]
    rw [trTy_congr (V := (withDef K A d).val) (V' := A.val) rfl rfl]

theorem noConst_inst (n : OTName) (σ : String → HolType) : (t : Term) → noConst n t → noConst n (tmTySubst σ t)
  | .mk _ (.bvar _ _), _ => trivial
  | .mk _ (.fvar _ _), _ => trivial
  | .mk _ (.const _ _ _), h => h
  | .mk _ (.app f a _), h => ⟨noConst_inst n σ f h.1, noConst_inst n σ a h.2⟩
  | .mk _ (.abs _ x _), h => ⟨trivial, noConst_inst n σ x h.2⟩

/-- `d` at an instance does not depend on what the instance gives to a variable that is not its type's. -/
theorem HolDef.Ok.inst {d : HolDef} (hd : d.Ok) (σ : String → HolType) :
    tmTySubst (instOf d.ty (tySubst σ d.ty)) d.body = tmTySubst σ d.body := by
  obtain ⟨w⟩ := hd.typed
  refine tmTySubst_agree w ?_ (by simp)
  exact leafAll_mono (fun _ _ ty h => tyVarsAll_occ ty fun s hs => instOf_tySubst (h s hs) σ)
    (fun _ ty h => tyVarsAll_occ ty fun s hs => instOf_tySubst (h s hs) σ)
    (fun ty h => tyVarsAll_occ ty fun s hs => instOf_tySubst (h s hs) σ) _ hd.vars

theorem withDef_agrees {A : Carriers} {S : Theory} {d : HolDef} (hd : d.Ok)
    (hn : d.name ∉ S.consts.map (·.name) ++ S.defs.map (·.name)) (hu : ∀ t ∈ S.defs.map (·.body), noConst d.name t)
    (hself : noConst d.name d.body) (a : Agrees K S A.val A.wit) :
    Agrees K { S with defs := d :: S.defs } (withDef K A d).val (withDef K A d).wit := by
  simp only [List.mem_append, List.mem_map, not_or, not_exists, not_and] at hn
  refine ⟨a.ops, fun c hc' σ => ?_, fun c hc' σ => ?_⟩
  · rw [withDef_cn A d (fun h => hn.1 c hc' h.1), a.consts c hc' σ, c.at_congr (V := A.val) (V' := (withDef K A d).val) rfl rfl]
    simp only [ConstDef.at, withDef_wit]
  · rcases List.mem_cons.mp hc' with rfl | hc'
    · rw [trTm_withDef A c [] _ 0 (noConst_inst _ σ _ hself)]
      simp only [Carriers.val, withDef, tySubst_instOf, isUndef, and_self, ite_true, Option.getD_some]
      exact congrArg (trTm K A.val [] 0) (hd.inst σ)
    · rw [withDef_cn A d (fun h => hn.2 c hc' h.1), a.defs c hc' σ,
        trTm_withDef A d [] _ 0 (noConst_inst _ σ _ (hu _ (List.mem_map_of_mem hc')))]

/-- Fewer names before, and fewer terms, ask less. -/
theorem DefsOk.sub : (ds : List HolDef) → {old old' : List OTName} → {used used' : List Term} → (∀ n ∈ old', n ∈ old) →
    (∀ t ∈ used', t ∈ used) → DefsOk old used ds → DefsOk old' used' ds
  | [], _, _, _, _, _, _, _ => trivial
  | _ :: ds, _, _, _, _, ho, hu, ⟨h1, h2, h3, h4, h5, h6⟩ =>
    ⟨h1, h2, fun h => h3 (ho _ h), fun t ht => h4 t (hu t ht), h5, DefsOk.sub ds
      (fun _ hn => (List.mem_cons.mp hn).elim (fun e => e ▸ List.mem_cons_self) fun hn => List.mem_cons_of_mem _ (ho _ hn))
      (fun _ ht => (List.mem_cons.mp ht).elim (fun e => e ▸ List.mem_cons_self) fun ht => List.mem_cons_of_mem _ (hu _ ht)) h6⟩

/-- **Definitions can always be read.** Carriers that agree with a theory extend to ones that agree with it and with any definitions in order after it. -/
theorem withDefs_agrees (hK : K.Ok T) {b : Nat} {Γ : LCtx} : (ds : List HolDef) → {A : Carriers} → {S : Theory} →
    DefsOk (S.consts.map (·.name) ++ S.defs.map (·.name)) (S.defs.map (·.body)) ds → A.Ok T b Γ → Agrees K S A.val A.wit →
    (withDefs K A ds).Ok T b Γ ∧ Agrees K { S with defs := ds.reverse ++ S.defs } (withDefs K A ds).val (withDefs K A ds).wit
  | [], _, _, _, hA, a => ⟨hA, a⟩
  | d :: ds, A, S, ⟨h1, _, h3, h4, h5, h6⟩, hA, a => by
    have := withDefs_agrees hK ds (S := { S with defs := d :: S.defs })
      (DefsOk.sub ds (fun n hn => by simpa [or_left_comm] using hn) (fun t ht => ht) h6) (withDef_ok hK hA h1) (withDef_agrees h1 h3 h4 h5 a)
    simpa [withDefs] using this

theorem DefsOk.ok : {ds : List HolDef} → {old : List OTName} → {used : List Term} → DefsOk old used ds → ∀ d ∈ ds, d.Ok ∧ d.name ≠ eqName
  | _ :: _, _, _, ⟨h1, h2, _, _, _, h6⟩, x, hx => (List.mem_cons.mp hx).elim (fun e => e ▸ ⟨h1, h2⟩) (DefsOk.ok h6 x)

/-! ## Checking definitions -/

/-- The type of a term under binders of the types `Γ`, if it is well typed. -/
def typeIn : List HolType → Term → Option HolType
  | Γ, .mk _ (.bvar i ty) => if Γ[i]? = some ty then some ty else none
  | _, .mk _ (.fvar _ ty) => some ty
  | _, .mk _ (.const _ _ ty) => some ty
  | Γ, .mk _ (.app f a cod) =>
    match typeIn Γ f, typeIn Γ a with
    | some tf, some dom => if tf = arrowAt 0 dom cod then some cod else none
    | _, _ => none
  | Γ, .mk _ (.abs bty x ty) =>
    match typeIn (bty :: Γ) x with
    | some cod => if ty = arrowAt 0 bty cod then some ty else none
    | none => none

theorem typeIn_sound : (t : Term) → {Γ : List HolType} → {ty : HolType} → typeIn Γ t = some ty → Nonempty (Wt Γ t ty)
  | .mk id (.bvar i ty), Γ, _, h => by
    simp only [typeIn] at h
    split at h
    · rename_i hi; cases h; exact ⟨.bvar Γ i ty id hi⟩
    · cases h
  | .mk id (.fvar n ty), Γ, _, h => by simp only [typeIn] at h; cases h; exact ⟨.fvar Γ n ty id⟩
  | .mk id (.const n p ty), Γ, _, h => by simp only [typeIn] at h; cases h; exact ⟨.const Γ n p ty id⟩
  | .mk id (.app f a cod), Γ, _, h => by
    simp only [typeIn] at h
    split at h
    · rename_i tf dom hf ha
      split at h
      · rename_i e; cases h; subst e
        obtain ⟨wf⟩ := typeIn_sound f hf
        obtain ⟨wa⟩ := typeIn_sound a ha
        exact ⟨.app Γ f a dom cod 0 id wf wa⟩
      · cases h
    · cases h
  | .mk id (.abs bty x ty), Γ, _, h => by
    simp only [typeIn] at h
    split at h
    · rename_i cod hx
      split at h
      · rename_i e; cases h; subst e
        obtain ⟨wx⟩ := typeIn_sound x hx
        exact ⟨.abs Γ x bty cod 0 id wx⟩
      · cases h
    · cases h

/-- `leafAll`, computed. -/
def leaves (pc : OTName → CProv → HolType → Bool) (pf : OTName → HolType → Bool) (pt : HolType → Bool) : Term → Bool
  | .mk _ (.const n p ty) => pc n p ty
  | .mk _ (.fvar n ty) => pf n ty
  | .mk _ (.bvar _ _) => true
  | .mk _ (.app f a _) => leaves pc pf pt f && leaves pc pf pt a
  | .mk _ (.abs bty x _) => pt bty && leaves pc pf pt x

theorem leaves_all {pc : OTName → CProv → HolType → Bool} {pf : OTName → HolType → Bool} {pt : HolType → Bool} {qc : OTName → CProv → HolType → Prop}
    {qf : OTName → HolType → Prop} {qt : HolType → Prop} (hc : ∀ n p ty, pc n p ty = true → qc n p ty) (hf : ∀ n ty, pf n ty = true → qf n ty)
    (ht : ∀ ty, pt ty = true → qt ty) : (t : Term) → leaves pc pf pt t = true → leafAll qc qf qt t
  | .mk _ (.const n p ty), h => hc n p ty h
  | .mk _ (.fvar n ty), h => hf n ty h
  | .mk _ (.bvar _ _), _ => trivial
  | .mk _ (.app f a _), h => by
    simp only [leaves, Bool.and_eq_true] at h
    exact ⟨leaves_all hc hf ht f h.1, leaves_all hc hf ht a h.2⟩
  | .mk _ (.abs _ x _), h => by
    simp only [leaves, Bool.and_eq_true] at h
    exact ⟨ht _ h.1, leaves_all hc hf ht x h.2⟩

mutual
/-- Every type variable of the type is one of `ty`'s. -/
def varsOf (ty : HolType) : HolType → Bool
  | .mk _ (.var s) => occ s ty
  | .mk _ (.op _ _ as) => varsOfList ty as
def varsOfList (ty : HolType) : List HolType → Bool
  | [] => true
  | a :: as => varsOf ty a && varsOfList ty as
end

mutual
theorem varsOf_occ {ty : HolType} {s : String} : (t : HolType) → varsOf ty t = true → occ s t = true → occ s ty = true
  | .mk _ (.var v), h, hs => by
    simp only [occ, decide_eq_true_eq] at hs
    subst hs; exact h
  | .mk _ (.op _ _ as), h, hs => varsOfList_occ as h hs
theorem varsOfList_occ {ty : HolType} {s : String} : (ts : List HolType) → varsOfList ty ts = true → occList s ts = true → occ s ty = true
  | a :: as, h, hs => by
    simp only [varsOfList, Bool.and_eq_true] at h
    simp only [occList, Bool.or_eq_true] at hs
    exact hs.elim (varsOf_occ a h.1) (varsOfList_occ as h.2)
end

/-- No type of the term changes when each variable stands for itself. -/
def erased : Term → Bool
  | .mk _ (.const _ _ ty) | .mk _ (.fvar _ ty) | .mk _ (.bvar _ ty) => decide (tySubst σ0 ty = ty)
  | .mk _ (.app f a ty) => erased f && erased a && decide (tySubst σ0 ty = ty)
  | .mk _ (.abs bty x ty) => decide (tySubst σ0 bty = bty) && erased x && decide (tySubst σ0 ty = ty)

theorem erased_eq : (t : Term) → erased t = true → tmTySubst σ0 t = t
  | .mk _ (.const _ _ _), h | .mk _ (.fvar _ _), h | .mk _ (.bvar _ _), h => by simp only [tmTySubst, of_decide_eq_true h]
  | .mk _ (.app f a _), h => by
    simp only [erased, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [tmTySubst, erased_eq f h.1.1, erased_eq a h.1.2, h.2]
  | .mk _ (.abs _ x _), h => by
    simp only [erased, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [tmTySubst, erased_eq x h.1.2, h.1.1, h.2]

def HolDef.check (d : HolDef) : Bool :=
  decide (typeIn [] d.body = some d.ty) && leaves (fun _ _ _ => true) (fun _ _ => false) (fun _ => true) d.body &&
    leaves (fun _ _ ty => varsOf d.ty ty) (fun _ ty => varsOf d.ty ty) (varsOf d.ty) d.body &&
    decide (tySubst σ0 d.ty = d.ty) && erased d.body

theorem HolDef.check_ok {d : HolDef} (h : d.check = true) : d.Ok := by
  simp only [HolDef.check, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨typeIn_sound _ h.1.1.1.1, leaves_all (fun _ _ _ _ => trivial) (fun _ _ h => by cases h) (fun _ _ => trivial) _ h.1.1.1.2,
    leaves_all (fun _ _ _ h _ => varsOf_occ _ h) (fun _ _ h _ => varsOf_occ _ h) (fun _ h _ => varsOf_occ _ h) _ h.1.1.2,
    h.1.2, erased_eq _ h.2⟩

def lacks (n : OTName) (t : Term) : Bool := leaves (fun m p _ => !(decide (m = n) && isUndef p)) (fun _ _ => true) (fun _ => true) t

theorem lacks_noConst {n : OTName} {t : Term} (h : lacks n t = true) : noConst n t :=
  leaves_all (fun _ _ _ h c => by simp [c.1, c.2, isUndef] at h) (fun _ _ _ => trivial) (fun _ _ => trivial) t h

/-- `DefsOk`, computed. -/
def checkDefs : List OTName → List Term → List HolDef → Bool
  | _, _, [] => true
  | old, used, d :: ds => d.check && decide (d.name ≠ eqName ∧ d.name ∉ old) && used.all (lacks d.name) && lacks d.name d.body &&
      checkDefs (d.name :: old) (d.body :: used) ds

theorem checkDefs_ok : (ds : List HolDef) → {old : List OTName} → {used : List Term} → checkDefs old used ds = true → DefsOk old used ds
  | [], _, _, _ => trivial
  | d :: ds, _, _, h => by
    simp only [checkDefs, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨⟨⟨h1, h2, h3⟩, h4⟩, h5⟩, h6⟩ := h
    exact ⟨HolDef.check_ok h1, h2, h3, fun t ht => lacks_noConst (h4 t ht), lacks_noConst h5, checkDefs_ok ds h6⟩

end PanZk.ZkHol.HolToLean

#assert_std_axioms PanZk.ZkHol.HolToLean.theoryClass PanZk.ZkHol.HolToLean.theory_to_lean PanZk.ZkHol.HolToLean.HolDef.holds
  PanZk.ZkHol.HolToLean.withDefs_agrees PanZk.ZkHol.HolToLean.checkDefs_ok
