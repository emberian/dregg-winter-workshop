-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkLean.ConvCert

/-!
# PanZk.ZkLean.KernelSorts — the typing judgment, with the sorts it types recorded

`EqIn S T Γ a b A` is `DefEq T Γ a b A` derived with `Sort u : Sort (u + 1)` used only for levels `u` in
`S`. A typing is the diagonal `EqIn S T Γ e e A`, so one inductive covers both judgments of `ConvCert`.

* `EqIn.defEq`: what it derives is derivable.
* `defEq_iff_sorts`, `hasType_iff_sorts`: every derivation uses finitely many sorts, so the judgments are the union of
  their restrictions to finite lists of levels.
-/

namespace PanZk.ZkLean

set_option autoImplicit false

/-- `DefEq`, with `Sort u : Sort (u + 1)` for `u` in `S` only. -/
inductive EqIn (S : Level → Prop) (T : TCtx) : LCtx → Expr → Expr → Expr → Prop where
  | symm {Γ a b A} : EqIn S T Γ a b A → EqIn S T Γ b a A
  | trans {Γ a b c A} : EqIn S T Γ a b A → EqIn S T Γ b c A → EqIn S T Γ a c A
  | convType {Γ a b A B u} : EqIn S T Γ a b A → EqIn S T Γ A B (.sort u) → EqIn S T Γ a b B
  | fvar {Γ x d} : Γ.find? x = some d → EqIn S T Γ (.fvar x) (.fvar x) d.ty
  | sort {Γ u} : S u → u.paramsIn T.lps = true → EqIn S T Γ (.sort u) (.sort u) (.sort (.succ u))
  | const {Γ c us ci} : T.env.find? c = some ci → us.length = ci.lparams.length →
      us.all (Level.paramsIn T.lps) = true →
      EqIn S T Γ (.const c us) (.const c us) (ci.type.instLevels ci.lparams us)
  | app {Γ f f' a a' A B} : EqIn S T Γ f f' (.forallE A B) → EqIn S T Γ a a' A →
      EqIn S T Γ (.app f a) (.app f' a') (Expr.inst1 B a)
  | lam {Γ x A A' u b b' B} : Γ.fresh x = true → EqIn S T Γ A A' (.sort u) → EqIn S T (.cdecl x A :: Γ) b b' B →
      EqIn S T Γ (.lam A (Expr.abstractAt x 0 b)) (.lam A' (Expr.abstractAt x 0 b')) (.forallE A (Expr.abstractAt x 0 B))
  | forallE {Γ x A A' u b b' v} : Γ.fresh x = true → EqIn S T Γ A A' (.sort u) →
      EqIn S T (.cdecl x A :: Γ) b b' (.sort v) →
      EqIn S T Γ (.forallE A (Expr.abstractAt x 0 b)) (.forallE A' (Expr.abstractAt x 0 b')) (.sort (.imax u v))
  | letE {Γ x A u v b B} : Γ.fresh x = true → EqIn S T Γ A A (.sort u) → EqIn S T Γ v v A →
      EqIn S T (.ldecl x A v :: Γ) b b B →
      EqIn S T Γ (.letE A v (Expr.abstractAt x 0 b)) (.letE A v (Expr.abstractAt x 0 b))
        (Expr.inst1 (Expr.abstractAt x 0 B) v)
  | lit {Γ n nat z sc} : T.env.natIds = some (nat, z, sc) →
      EqIn S T Γ (.lit (.natVal n)) (.lit (.natVal n)) (.const nat [])
  | proj {Γ s i e e' us params F} : EqIn S T Γ e e' (Expr.mkApps (.const s us) params) →
      projType T.env s us params e i = some F → EqIn S T Γ (.proj s i e) (.proj s i e') F
  | beta {Γ A b a B} : EqIn S T Γ (.lam A b) (.lam A b) (.forallE A B) → EqIn S T Γ a a A →
      EqIn S T Γ (.app (.lam A b) a) (Expr.inst1 b a) (Expr.inst1 B a)
  | delta {Γ c us lps v A} : T.env.defnVal? c = some (lps, v) → us.length = lps.length →
      EqIn S T Γ (.const c us) (.const c us) A → EqIn S T Γ (.const c us) (v.instLevels lps us) A
  | zetaLet {Γ ty v b A} : EqIn S T Γ (.letE ty v b) (.letE ty v b) A →
      EqIn S T Γ (.letE ty v b) (Expr.inst1 b v) A
  | zetaFVar {Γ x ty v} : Γ.find? x = some (.ldecl x ty v) → EqIn S T Γ (.fvar x) v ty
  | iota {Γ r us lps ri pre k cus cargs extra rule A} :
      T.env.recInfo? r = some (lps, ri) → List.find? (fun rr => rr.ctor == k) ri.rules = some rule →
      us.length = lps.length → pre.length = ri.nparams + ri.nmotives + ri.nminors + ri.nindices →
      cargs.length = ri.nparams + rule.nfields →
      EqIn S T Γ (Expr.mkApps (.const r us) (pre ++ [Expr.mkApps (.const k cus) cargs] ++ extra))
        (Expr.mkApps (.const r us) (pre ++ [Expr.mkApps (.const k cus) cargs] ++ extra)) A →
      EqIn S T Γ (Expr.mkApps (.const r us) (pre ++ [Expr.mkApps (.const k cus) cargs] ++ extra))
        (Expr.mkApps (rule.rhs.instLevels lps us)
          (pre.take (ri.nparams + ri.nmotives + ri.nminors) ++ cargs.drop ri.nparams ++ extra)) A
  | projStruct {Γ s i k cus cargs info f A} : T.env.structInfo? s = some (info, k) →
      cargs[info.nparams + i]? = some f →
      EqIn S T Γ (.proj s i (Expr.mkApps (.const k cus) cargs)) (.proj s i (Expr.mkApps (.const k cus) cargs)) A →
      EqIn S T Γ (.proj s i (Expr.mkApps (.const k cus) cargs)) f A
  | natLitSucc {Γ n nat z sc A} : T.env.natIds = some (nat, z, sc) →
      EqIn S T Γ (.lit (.natVal (n + 1))) (.lit (.natVal (n + 1))) A →
      EqIn S T Γ (.lit (.natVal (n + 1))) (.app (.const sc []) (.lit (.natVal n))) A
  | natLitZero {Γ nat z sc A} : T.env.natIds = some (nat, z, sc) →
      EqIn S T Γ (.lit (.natVal 0)) (.lit (.natVal 0)) A → EqIn S T Γ (.lit (.natVal 0)) (.const z []) A
  | sortEq {Γ u v A} : Level.equiv u v = true → v.paramsIn T.lps = true →
      EqIn S T Γ (.sort u) (.sort u) A → EqIn S T Γ (.sort u) (.sort v) A
  | constLevels {Γ c us vs A} : Level.equivList us vs = true → vs.all (Level.paramsIn T.lps) = true →
      EqIn S T Γ (.const c us) (.const c us) A → EqIn S T Γ (.const c us) (.const c vs) A
  | etaLam {Γ f A B} : EqIn S T Γ f f (.forallE A B) →
      EqIn S T Γ (.lam A (.app (Expr.liftLoose 0 1 f) (.bvar 0))) f (.forallE A B)
  | proofIrrel {Γ p q P} : EqIn S T Γ P P (.sort .zero) → EqIn S T Γ p p P → EqIn S T Γ q q P →
      EqIn S T Γ p q P

namespace EqIn
variable {S : Level → Prop} {T : TCtx}

theorem left {Γ : LCtx} {a b A : Expr} (h : EqIn S T Γ a b A) : EqIn S T Γ a a A := .trans h (.symm h)
theorem right {Γ : LCtx} {a b A : Expr} (h : EqIn S T Γ a b A) : EqIn S T Γ b b A := .trans (.symm h) h

theorem mono {S' : Level → Prop} (hS : ∀ u, S u → S' u) {Γ : LCtx} {a b A : Expr} (h : EqIn S T Γ a b A) :
    EqIn S' T Γ a b A := by
  induction h with
  | symm _ ih => exact .symm ih
  | trans _ _ i1 i2 => exact .trans i1 i2
  | convType _ _ i1 i2 => exact .convType i1 i2
  | fvar h => exact .fvar h
  | sort h1 h2 => exact .sort (hS _ h1) h2
  | const h1 h2 h3 => exact .const h1 h2 h3
  | app _ _ i1 i2 => exact .app i1 i2
  | lam h _ _ i1 i2 => exact .lam h i1 i2
  | forallE h _ _ i1 i2 => exact .forallE h i1 i2
  | letE h _ _ _ i1 i2 i3 => exact .letE h i1 i2 i3
  | lit h => exact .lit h
  | proj _ h i1 => exact .proj i1 h
  | beta _ _ i1 i2 => exact .beta i1 i2
  | delta h1 h2 _ i1 => exact .delta h1 h2 i1
  | zetaLet _ i1 => exact .zetaLet i1
  | zetaFVar h => exact .zetaFVar h
  | iota h1 h2 h3 h4 h5 _ i1 => exact .iota h1 h2 h3 h4 h5 i1
  | projStruct h1 h2 _ i1 => exact .projStruct h1 h2 i1
  | natLitSucc h _ i1 => exact .natLitSucc h i1
  | natLitZero h _ i1 => exact .natLitZero h i1
  | sortEq h1 h2 _ i1 => exact .sortEq h1 h2 i1
  | constLevels h1 h2 _ i1 => exact .constLevels h1 h2 i1
  | etaLam _ i1 => exact .etaLam i1
  | proofIrrel _ _ _ i1 i2 i3 => exact .proofIrrel i1 i2 i3

/-- What the restricted judgment derives is derivable. -/
theorem defEq {Γ : LCtx} {a b A : Expr} (h : EqIn S T Γ a b A) : DefEq T Γ a b A := by
  induction h with
  | symm _ ih => exact .symm ih
  | trans _ _ i1 i2 => exact .trans i1 i2
  | convType _ _ i1 i2 => exact .convType i1 i2
  | fvar h => exact .refl (.fvar h)
  | sort _ h2 => exact .refl (.sort h2)
  | const h1 h2 h3 => exact .refl (.const h1 h2 h3)
  | app _ _ i1 i2 => exact .congApp i1 i2
  | lam h _ _ i1 i2 => exact .congLam h i1 i2
  | forallE h _ _ i1 i2 => exact .congForall h i1 i2
  | letE h _ _ _ i1 i2 i3 => exact .refl (.letE h i1.left i2.left i3.left)
  | lit h => exact .refl (.lit h)
  | proj _ h i1 => exact .congProj i1 h
  | beta _ _ i1 i2 => exact .beta i1.left i2.left
  | delta h1 h2 _ i1 => exact .delta h1 h2 i1.left
  | zetaLet _ i1 => exact .zetaLet i1.left
  | zetaFVar h => exact .zetaFVar h
  | iota h1 h2 h3 h4 h5 _ i1 => exact .iota h1 h2 h3 h4 h5 i1.left
  | projStruct h1 h2 _ i1 => exact .projStruct h1 h2 i1.left
  | natLitSucc h _ i1 => exact .natLitSucc h i1.left
  | natLitZero h _ i1 => exact .natLitZero h i1.left
  | sortEq h1 h2 _ i1 => exact .sortEq h1 h2 i1.left
  | constLevels h1 h2 _ i1 => exact .constLevels h1 h2 i1.left
  | etaLam _ i1 => exact .etaLam i1.left
  | proofIrrel _ _ _ i1 i2 i3 => exact .proofIrrel i1.left i2.left i3.left

theorem hasType {Γ : LCtx} {e A : Expr} (h : EqIn S T Γ e e A) : HasType T Γ e A := h.defEq.left

end EqIn

/-! ## Every derivation uses finitely many sorts -/

/-- Derivable with the sorts of a finite list. -/
abbrev OfList (T : TCtx) (Γ : LCtx) (a b A : Expr) : Prop := ∃ L : List Level, EqIn (· ∈ L) T Γ a b A

theorem OfList.two {T : TCtx} {Γ₁ Γ₂ : LCtx} {a b A a' b' A' : Expr} (h : OfList T Γ₁ a b A) (h' : OfList T Γ₂ a' b' A') :
    ∃ L : List Level, EqIn (· ∈ L) T Γ₁ a b A ∧ EqIn (· ∈ L) T Γ₂ a' b' A' := by
  obtain ⟨L, h⟩ := h
  obtain ⟨L', h'⟩ := h'
  exact ⟨L ++ L', h.mono fun _ m => List.mem_append_left _ m, h'.mono fun _ m => List.mem_append_right _ m⟩

theorem OfList.three {T : TCtx} {Γ₁ Γ₂ Γ₃ : LCtx} {a b A a' b' A' a'' b'' A'' : Expr} (h : OfList T Γ₁ a b A)
    (h' : OfList T Γ₂ a' b' A') (h'' : OfList T Γ₃ a'' b'' A'') :
    ∃ L : List Level, EqIn (· ∈ L) T Γ₁ a b A ∧ EqIn (· ∈ L) T Γ₂ a' b' A' ∧ EqIn (· ∈ L) T Γ₃ a'' b'' A'' := by
  obtain ⟨L, h, h'⟩ := OfList.two h h'
  obtain ⟨L', h''⟩ := h''
  exact ⟨L ++ L', h.mono fun _ m => List.mem_append_left _ m, h'.mono fun _ m => List.mem_append_left _ m,
    h''.mono fun _ m => List.mem_append_right _ m⟩

mutual
theorem DefEq.sorts {T : TCtx} : ∀ {Γ : LCtx} {a b A : Expr}, DefEq T Γ a b A → OfList T Γ a b A
  | _, _, _, _, .refl h => h.sorts
  | _, _, _, _, .symm h => let ⟨L, h⟩ := h.sorts; ⟨L, .symm h⟩
  | _, _, _, _, .trans h h' => let ⟨L, h, h'⟩ := OfList.two h.sorts h'.sorts; ⟨L, .trans h h'⟩
  | _, _, _, _, .convType h h' => let ⟨L, h, h'⟩ := OfList.two h.sorts h'.sorts; ⟨L, .convType h h'⟩
  | _, _, _, _, .beta h h' => let ⟨L, h, h'⟩ := OfList.two h.sorts h'.sorts; ⟨L, .beta h h'⟩
  | _, _, _, _, .delta h1 h2 h => let ⟨L, h⟩ := h.sorts; ⟨L, .delta h1 h2 h⟩
  | _, _, _, _, .zetaLet h => let ⟨L, h⟩ := h.sorts; ⟨L, .zetaLet h⟩
  | _, _, _, _, .zetaFVar h => ⟨[], .zetaFVar h⟩
  | _, _, _, _, .iota h1 h2 h3 h4 h5 h => let ⟨L, h⟩ := h.sorts; ⟨L, .iota h1 h2 h3 h4 h5 h⟩
  | _, _, _, _, .projStruct h1 h2 h => let ⟨L, h⟩ := h.sorts; ⟨L, .projStruct h1 h2 h⟩
  | _, _, _, _, .natLitSucc h1 h => let ⟨L, h⟩ := h.sorts; ⟨L, .natLitSucc h1 h⟩
  | _, _, _, _, .natLitZero h1 h => let ⟨L, h⟩ := h.sorts; ⟨L, .natLitZero h1 h⟩
  | _, _, _, _, .sortEq h1 h2 h => let ⟨L, h⟩ := h.sorts; ⟨L, .sortEq h1 h2 h⟩
  | _, _, _, _, .constLevels h1 h2 h => let ⟨L, h⟩ := h.sorts; ⟨L, .constLevels h1 h2 h⟩
  | _, _, _, _, .congApp h h' => let ⟨L, h, h'⟩ := OfList.two h.sorts h'.sorts; ⟨L, .app h h'⟩
  | _, _, _, _, .congLam hx h h' => let ⟨L, h, h'⟩ := OfList.two h.sorts h'.sorts; ⟨L, .lam hx h h'⟩
  | _, _, _, _, .congForall hx h h' => let ⟨L, h, h'⟩ := OfList.two h.sorts h'.sorts; ⟨L, .forallE hx h h'⟩
  | _, _, _, _, .congProj h h1 => let ⟨L, h⟩ := h.sorts; ⟨L, .proj h h1⟩
  | _, _, _, _, .etaLam h => let ⟨L, h⟩ := h.sorts; ⟨L, .etaLam h⟩
  | _, _, _, _, .proofIrrel h h' h'' =>
    let ⟨L, h, h', h''⟩ := OfList.three h.sorts h'.sorts h''.sorts; ⟨L, .proofIrrel h h' h''⟩

theorem HasType.sorts {T : TCtx} : ∀ {Γ : LCtx} {e A : Expr}, HasType T Γ e A → OfList T Γ e e A
  | _, _, _, .fvar h => ⟨[], .fvar h⟩
  | _, _, _, .sort (u := u) h => ⟨[u], .sort (List.mem_singleton.2 rfl) h⟩
  | _, _, _, .const h1 h2 h3 => ⟨[], .const h1 h2 h3⟩
  | _, _, _, .app h h' => let ⟨L, h, h'⟩ := OfList.two h.sorts h'.sorts; ⟨L, .app h h'⟩
  | _, _, _, .lam hx h h' => let ⟨L, h, h'⟩ := OfList.two h.sorts h'.sorts; ⟨L, .lam hx h h'⟩
  | _, _, _, .forallE hx h h' => let ⟨L, h, h'⟩ := OfList.two h.sorts h'.sorts; ⟨L, .forallE hx h h'⟩
  | _, _, _, .letE hx h h' h'' =>
    let ⟨L, h, h', h''⟩ := OfList.three h.sorts h'.sorts h''.sorts; ⟨L, .letE hx h h' h''⟩
  | _, _, _, .lit h => ⟨[], .lit h⟩
  | _, _, _, .proj h h1 => let ⟨L, h⟩ := h.sorts; ⟨L, .proj h h1⟩
  | _, _, _, .conv h h' => let ⟨L, h, h'⟩ := OfList.two h.sorts h'.sorts; ⟨L, .convType h h'⟩
  | _, _, _, .ofDefEq h => let ⟨L, h⟩ := h.sorts; ⟨L, h.right⟩
end

theorem defEq_iff_sorts {T : TCtx} {Γ : LCtx} {a b A : Expr} :
    DefEq T Γ a b A ↔ ∃ L : List Level, EqIn (· ∈ L) T Γ a b A := ⟨DefEq.sorts, fun ⟨_, h⟩ => h.defEq⟩

theorem hasType_iff_sorts {T : TCtx} {Γ : LCtx} {e A : Expr} :
    HasType T Γ e A ↔ ∃ L : List Level, EqIn (· ∈ L) T Γ e e A := ⟨HasType.sorts, fun ⟨_, h⟩ => h.hasType⟩

end PanZk.ZkLean
