-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkHol.HolToLean
import PanZk.HolMeta.SatClass

/-!
# HOL theories with constants and axioms, in the Lean kernel

`HolToLean.deriv_to_lean` takes a class of valuations in which a theory's axioms hold. This file gives the class of a theory
whose constants have Lean meanings. A `ConstDef` is a constant of the theory with an expression for it: at the instance of its
generic type by `σ`, the expression is applied to the types that `σ` gives some of the type variables, and to elements of some of
them (HOL's types all have one, and `@` needs it). `theoryClass` is the class of the valuations that agree with a list of such
definitions; it is closed under the kernel's three moves because an instance of an instance is an instance.

`theory_to_lean`: a derivation from axioms that hold in the class (`AxHolds`) gives a proof term of the translated
sequent. A theorem of the Lean environment is a way to have `AxHolds`: `PanZk.ZkHol.HolBase` has HOL's base this way.
-/

namespace PanZk.ZkHol.HolToLean

open PanZk.OpenTheory
open PanZk.HolMeta
open PanZk.ZkLean

set_option autoImplicit false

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

/-- An element of every type. -/
structure Witness (T : TCtx) (V : Val) (b : Nat) (Γ : LCtx) (wit : HolType → Expr) : Prop where
  clean : ∀ t, Clean b (wit t)
  typed : ∀ t Γ', Ext Γ Γ' → HasType T Γ' (wit t) (trTy V t)

/-- `V` reads every instance of every constant of `S` as its definition says. -/
def Agrees (S : List ConstDef) (V : Val) (wit : HolType → Expr) : Prop :=
  ∀ d ∈ S, ∀ σ, V.cn d.name d.prov (tySubst σ d.gty) = d.at V wit σ

variable {K : Kit} {T : TCtx}

theorem ConstDef.at_congr (d : ConstDef) {V V' : Val} (htv : V.tv = V'.tv) (hop : V.op = V'.op) (wit : HolType → Expr)
    (σ : String → HolType) : d.at V wit σ = d.at V' wit σ := by
  simp only [ConstDef.at, trTy_congr htv hop]

/-- No constant of the list is primitive equality, which the translation reads by itself. -/
def NoEq (S : List ConstDef) : Prop := ∀ d ∈ S, d.name ≠ eqName ∨ d.prov ≠ .undef

theorem trConst_def {S : List ConstDef} (hS : NoEq S) {d : ConstDef} (hd : d ∈ S) (V : Val) (ty : HolType) :
    trConst K V d.name d.prov ty = V.cn d.name d.prov ty := by
  have : eqHead? d.name d.prov ty = none := by
    unfold eqHead?
    split
    · rename_i e
      rcases hS d hd with h | h
      · rw [ite_eq_right h]
      · exact absurd e h
    · rfl
  simp only [trConst, this]

/-- The valuations that agree with `S`. -/
def theoryClass (hK : K.Ok T) (S : List ConstDef) (hS : NoEq S) : VClass K T where
  mem V b Γ := V.Ok T b Γ ∧ ∃ wit, Witness T V b Γ wit ∧ Agrees S V wit
  ok h := h.1
  mono := fun ⟨h, wit, w, a⟩ hb hΓ =>
    ⟨h.mono hb hΓ, wit, ⟨fun t => (w.clean t).mono hb, fun t Γ' h' => w.typed t Γ' (hΓ.trans h')⟩, a⟩
  inst := fun {V b Γ} ⟨h, wit, w, a⟩ σ => by
    refine ⟨h.inst hK σ, fun t => wit (tySubst σ t), ⟨fun t => w.clean _, fun t Γ' h' => ?_⟩, fun d hd τ => ?_⟩
    · rw [trTy_inst]; exact w.typed _ Γ' h'
    · show trConst K V d.name d.prov (tySubst σ (tySubst τ d.gty)) = _
      rw [trConst_def hS hd, tySubst_comp, a d hd]
      simp only [ConstDef.at, trTy_inst]; rfl
  sub := fun {V b Γ} ⟨h, wit, w, a⟩ θ =>
    ⟨h.sub hK θ, wit, ⟨w.clean, fun t Γ' h' => by rw [trTy_congr (V := V.sub K θ) (V' := V) rfl rfl]; exact w.typed t Γ' h'⟩,
      fun d hd σ => (a d hd σ).trans (d.at_congr (V := V) (V' := V.sub K θ) rfl rfl wit σ)⟩
  upd := fun {V b Γ} ⟨h, wit, w, a⟩ n ty x hx hf =>
    ⟨h.upd n ty hx hf, wit,
      ⟨fun t => (w.clean t).mono (by omega), fun t Γ' h' => by
        rw [trTy_congr (V := V.upd n ty x) (V' := V) rfl rfl]; exact w.typed t Γ' ((Ext.push hf _).trans h')⟩,
      fun d hd σ => (a d hd σ).trans (d.at_congr (V := V) (V' := V.upd n ty x) rfl rfl wit σ)⟩

/-- The axiom `hs ⊢ c` holds under every valuation that agrees with `S`. -/
def AxHolds (K : Kit) (T : TCtx) (S : List ConstDef) (hs : List Term) (c : Term) : Prop :=
  ∀ V b Γ wit, V.Ok T b Γ → Witness T V b Γ wit → Agrees S V wit → SeqInh K T V Γ hs c

theorem axHolds_class (hK : K.Ok T) {S : List ConstDef} (hS : NoEq S) {axs : List (List Term × Term)}
    (hax : ∀ hs c, (hs, c) ∈ axs → AxHolds K T S hs c) :
    ∀ V b Γ, (theoryClass hK S hS).mem V b Γ → ∀ hs c, (hs, c) ∈ axs → SeqInh K T V Γ hs c :=
  fun V b Γ hV hs c m =>
    let ⟨h, wit, w, a⟩ : V.Ok T b Γ ∧ ∃ wit, Witness T V b Γ wit ∧ Agrees S V wit := hV
    hax hs c m V b Γ wit h w a

/-- **A theorem of a HOL theory is a theorem of the Lean kernel**, read with the meanings that `S` gives the constants. -/
theorem theory_to_lean (hK : K.Ok T) {S : List ConstDef} (hS : NoEq S) {axs : List (List Term × Term)}
    (hax : ∀ hs c, (hs, c) ∈ axs → AxHolds K T S hs c) {hs : List Term} {c : Term} (d : Deriv axs hs c) {V : Val} {b : Nat}
    {Γ : LCtx} {wit : HolType → Expr} (hV : V.Ok T b Γ) (w : Witness T V b Γ wit) (a : Agrees S V wit) :
    ∃ p, HasType T Γ p (trSeq K V hs c) :=
  deriv_to_lean_seq hK (theoryClass hK S hS) (axHolds_class hK hS hax) d (show _ ∧ _ from ⟨hV, wit, w, a⟩)

end PanZk.ZkHol.HolToLean

#assert_std_axioms PanZk.ZkHol.HolToLean.theoryClass PanZk.ZkHol.HolToLean.theory_to_lean
