/-
# PanZk.ZkLean.RawConv — what an untyped evaluator computes

`RawConv T Γ a b` relates two terms when a chain of `β`, `δ`, `ζ`, `ι`, projection and literal
steps, `η`, equal levels and congruence joins them, with no term typed along the way. It is the
relation an evaluator over closures or a congruence closure over a term graph establishes.

It is not the kernel's conversion and no typing follows from it: `HasType.conv` takes the typed
equation `DefEq`. `RawConv` relates ill-typed terms too, and its congruence rules carry
`proofIrrel` under ill-typed eliminations, so two related terms need not have a common type and
two well-typed related terms need not be equal in the kernel. The one connection is
`DefEq.raw`: an equation the kernel derives at a type is a `RawConv`.
-/
import PanZk.ZkLean.ConvCert

namespace PanZk.ZkLean

set_option autoImplicit false

/-- `a` and `b` are joined by untyped computation steps. Says nothing about types. -/
inductive RawConv (T : TCtx) : LCtx → Expr → Expr → Prop where
  | refl {Γ e} : RawConv T Γ e e
  | symm {Γ a b} : RawConv T Γ a b → RawConv T Γ b a
  | trans {Γ a b c} : RawConv T Γ a b → RawConv T Γ b c → RawConv T Γ a c
  | beta {Γ ty b a} : RawConv T Γ (.app (.lam ty b) a) (Expr.inst1 b a)
  | delta {Γ c us lps v} : T.env.defnVal? c = some (lps, v) → us.length = lps.length →
      RawConv T Γ (.const c us) (v.instLevels lps us)
  | zetaLet {Γ ty v b} : RawConv T Γ (.letE ty v b) (Expr.inst1 b v)
  | zetaFVar {Γ x ty v} : Γ.find? x = some (.ldecl x ty v) → RawConv T Γ (.fvar x) v
  | iota {Γ r us lps ri pre k cus cargs extra rule} :
      T.env.recInfo? r = some (lps, ri) → List.find? (fun rr => rr.ctor == k) ri.rules = some rule →
      us.length = lps.length → pre.length = ri.nparams + ri.nmotives + ri.nminors + ri.nindices →
      cargs.length = ri.nparams + rule.nfields →
      RawConv T Γ (Expr.mkApps (.const r us) (pre ++ [Expr.mkApps (.const k cus) cargs] ++ extra))
        (Expr.mkApps (rule.rhs.instLevels lps us)
          (pre.take (ri.nparams + ri.nmotives + ri.nminors) ++ cargs.drop ri.nparams ++ extra))
  | projStruct {Γ s i k cus cargs info f} : T.env.structInfo? s = some (info, k) →
      cargs[info.nparams + i]? = some f →
      RawConv T Γ (.proj s i (Expr.mkApps (.const k cus) cargs)) f
  | natLitSucc {Γ n nat z sc} : T.env.natIds = some (nat, z, sc) →
      RawConv T Γ (.lit (.natVal (n + 1))) (.app (.const sc []) (.lit (.natVal n)))
  | natLitZero {Γ nat z sc} : T.env.natIds = some (nat, z, sc) →
      RawConv T Γ (.lit (.natVal 0)) (.const z [])
  | sortEq {Γ u v} : Level.equiv u v = true → RawConv T Γ (.sort u) (.sort v)
  | constLevels {Γ c us vs} : Level.equivList us vs = true →
      RawConv T Γ (.const c us) (.const c vs)
  | congApp {Γ f f' a a'} : RawConv T Γ f f' → RawConv T Γ a a' →
      RawConv T Γ (.app f a) (.app f' a')
  | congLam {Γ x A A' b b'} : Γ.fresh x = true → RawConv T Γ A A' →
      RawConv T (.cdecl x A :: Γ) b b' →
      RawConv T Γ (.lam A (Expr.abstractAt x 0 b)) (.lam A' (Expr.abstractAt x 0 b'))
  | congForall {Γ x A A' b b'} : Γ.fresh x = true → RawConv T Γ A A' →
      RawConv T (.cdecl x A :: Γ) b b' →
      RawConv T Γ (.forallE A (Expr.abstractAt x 0 b)) (.forallE A' (Expr.abstractAt x 0 b'))
  | congProj {Γ s i e e'} : RawConv T Γ e e' → RawConv T Γ (.proj s i e) (.proj s i e')
  | etaLam {Γ f A B} : HasType T Γ f (.forallE A B) →
      RawConv T Γ (.lam A (.app (Expr.liftLoose 0 1 f) (.bvar 0))) f
  | proofIrrel {Γ p q P} : HasType T Γ P (.sort .zero) → HasType T Γ p P → HasType T Γ q P →
      RawConv T Γ p q

/-- An equation the kernel derives at a type is an untyped conversion. -/
theorem DefEq.raw {T : TCtx} : ∀ {Γ : LCtx} {a b A : Expr}, DefEq T Γ a b A → RawConv T Γ a b
  | _, _, _, _, .refl _ => .refl
  | _, _, _, _, .symm h => .symm h.raw
  | _, _, _, _, .trans h₁ h₂ => .trans h₁.raw h₂.raw
  | _, _, _, _, .convType h _ => h.raw
  | _, _, _, _, .beta _ _ => .beta
  | _, _, _, _, .delta hv hl _ => .delta hv hl
  | _, _, _, _, .zetaLet _ => .zetaLet
  | _, _, _, _, .zetaFVar hx => .zetaFVar hx
  | _, _, _, _, .iota hr hrule hu hp hc _ => .iota hr hrule hu hp hc
  | _, _, _, _, .projStruct hs hf _ => .projStruct hs hf
  | _, _, _, _, .natLitSucc hn _ => .natLitSucc hn
  | _, _, _, _, .natLitZero hn _ => .natLitZero hn
  | _, _, _, _, .sortEq hu _ _ => .sortEq hu
  | _, _, _, _, .constLevels hu _ _ => .constLevels hu
  | _, _, _, _, .congApp hf ha => .congApp hf.raw ha.raw
  | _, _, _, _, .congLam hx hA hb => .congLam hx hA.raw hb.raw
  | _, _, _, _, .congForall hx hA hb => .congForall hx hA.raw hb.raw
  | _, _, _, _, .congProj he _ => .congProj he.raw
  | _, _, _, _, .etaLam hf => .etaLam hf
  | _, _, _, _, .proofIrrel hP hp hq => .proofIrrel hP hp hq

/-! ## Congruence of argument lists -/

/-- Pointwise `RawConv` over argument spines. -/
inductive RawConvList (T : TCtx) (Γ : LCtx) : List Expr → List Expr → Prop where
  | nil : RawConvList T Γ [] []
  | cons {a b : Expr} {as bs : List Expr} : RawConv T Γ a b → RawConvList T Γ as bs →
      RawConvList T Γ (a :: as) (b :: bs)

theorem RawConv.mkApps {T : TCtx} {Γ : LCtx} {f f' : Expr} {as bs : List Expr}
    (hf : RawConv T Γ f f') (h : RawConvList T Γ as bs) :
    RawConv T Γ (Expr.mkApps f as) (Expr.mkApps f' bs) := by
  induction h generalizing f f' with
  | nil => exact hf
  | cons ha _ ih => exact ih (.congApp hf ha)

/-- Convertible arguments substituted into any body, through the `β`-redex over it. -/
theorem RawConv.inst1_right {T : TCtx} {Γ : LCtx} (b : Expr) {a a' : Expr}
    (ha : RawConv T Γ a a') : RawConv T Γ (Expr.inst1 b a) (Expr.inst1 b a') :=
  .trans (.symm (.beta (ty := .sort .zero))) (.trans (.congApp .refl ha) .beta)

end PanZk.ZkLean
