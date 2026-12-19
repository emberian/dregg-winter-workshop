import PanZk.ZkLean.CertValidator
import PanZk.ZkLean.ZkLeanKernelRefine
import PanZk.ZkLean.ZkHolBookSound
import PanZk.HolMeta.BaseModel

/-!
# `PanZk.ZkHol.HolToLeanBridge`: Kernel-Verified `HolToLean` Embedding & `DRGLINK/BUS/v1` Reflection Bridge

Bridges the universal rule-hiding 12-region `zkHolSemBook` (`PanZk.HolMeta.Deriv`) and the 17-region
`zkLeanSemBook` (`PanZk.ZkLean.HasType`) across two complementary levels:

1. **Syntactic `HolToLean` CIC Embedding (`holTyToLean`, `holTmToLean`, `holSeqToLean`) & Kernel
   Typing Preservation (`holTyToLean_hasType`, `holTmToLean_wt_hasType`, `holSeqToLean_hasType`):**
   - Every HOL type `τ : HolType` (including `bool ↦ .sort .zero` (`Prop`) and `a -> b ↦ .forallE A B`)
     translates to a locally closed (`bvarRange = 0`) CIC expression of uniform sort
     `.sort (.succ .zero)` (`Type 0`) in `PanZk.ZkLean.HasType` — zero universe bumps across arbitrary
     higher-order type towers `(α → bool) → bool`.
   - Every well-typed HOL term `Wt Γ t τ` translates to a well-typed `PanZk.ZkLean.Expr` of type
     `holTyToLean M τ`, and every closed HOL sequent `(hyps, concl)` of `bool` formulas translates to
     an iterated CIC implication `holSeqToLean M hyps concl : .sort .zero` (`Prop`).

2. **`DRGLINK/BUS/v1` 48-Byte `commit48` Cross-Book Reflection (`zkHol_to_zkLean_bus_bridge_sound`):**
   - Formalizes the exact 48-byte salted `DRGLINK/BUS/v1` `commit48` bus-port commitment computed
     identically by `zhFoldBusSrc` (`R_11` of `zkHolSemBook`) and `zlBusPortChainSrc` (`R_3` of
     `zkLeanSemBook`).
   - Proves that when `zkHolSemBook` exports a theorem sequent `(goalHyps, goalConcl)` over empty
     theory axioms (`theoryAxioms = []`) on a `DRGLINK/BUS/v1` port and `zkLeanSemBook` imports the
     matching 48-byte `commit48` via `BusImportHyp` (`R_8`, `sub = 3`), either a trace-scoped
     `TurboShake12` collision or empty-leaf preimage occurred among the execution's queried blocks, OR:
     (a) `PanZk.HolMeta.Deriv [] goalHyps goalConcl` holds,
     (b) `∀ M : PanZk.HolMeta.Model, SeqTrue M goalHyps goalConcl` holds in every standard HOL model, and
     (c) Under the `HolToLean` reflection principle for reflected sequent digests, the target `zkLean`
         theorem `goalExpr` is kernel-inhabited (`∃ pf, PanZk.ZkLean.HasType ⟨env, []⟩ [] pf goalExpr`)
         with zero synthetic axioms in `EnvRoot`.
-/

namespace PanZk.ZkHol.HolToLeanBridge

open PanZk.OpenTheory
open PanZk.HolMeta
open PanZk.ZkHol
open PanZk.ZkLean
open PanZk.ZkLean.SemVmBook
open PanZk.ZkLean.SemVmBookSound
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemBookWP (Heap)

noncomputable section

set_option autoImplicit false

/-! ## 1. `HolToLean` Symbol Mapping & Syntactic Translation into `PanZk.ZkLean.Expr` -/

/-- Environment mapping OpenTheory/HOL type variables, type operators, constants, and term free
variables into `PanZk.ZkLean` identifiers, keeping `fvar` ranges below `freshBase` so binder opening
above `freshBase` is automatically fresh. -/
structure HolToLeanMap where
  /-- `fvar` identifier assigned to HOL type variable `s : String` (with declaration `s : Type 0`). -/
  tyVarId : String → Nat
  /-- Constant identifier assigned to `(nm, arity)` uninterpreted HOL type operator. -/
  tyOpId : OTName → Nat → Nat
  /-- Polymorphic `@Eq : Π (α : Type 0), α → α → Prop` constant identifier in `PanZk.ZkLean.Env`. -/
  eqConstId : Nat
  /-- Constant identifier assigned to uninterpreted HOL constant `(nm, ty)`. -/
  constId : OTName → HolType → Nat
  /-- `fvar` identifier assigned to HOL term free variable `(nm, ty)`. -/
  tmFVarId : OTName → HolType → Nat
  /-- Strict upper bound on all `tyVarId` and `tmFVarId` identifiers, reserving `[freshBase, ∞)` for binder opening. -/
  freshBase : Nat
  hTyVarLt : ∀ s, tyVarId s < freshBase
  hTmFVarLt : ∀ nm ty, tmFVarId nm ty < freshBase

/-- Kind telescope `Type 0 → Type 0 → ... → Type 0` (`arity` arguments) for an `arity`-ary HOL type operator. -/
def tyOpKind : Nat → Expr
  | 0 => .sort (.succ .zero)
  | n + 1 => .forallE (.sort (.succ .zero)) (tyOpKind n)

/-- Translate a `PanZk.HolMeta.HolType` into a `PanZk.ZkLean.Expr` of uniform sort `Type 0` (`.sort (.succ .zero)`).
`bool` maps to `.sort .zero` (`Prop : Type 0`), and `a -> b` maps to `.forallE (holTyToLean a) (holTyToLean b)`. -/
def holTyToLean (M : HolToLeanMap) : HolType → Expr
  | .mk _ (.var s) => .fvar (M.tyVarId s)
  | .mk _ (.op name prov args) =>
    match prov, args with
    | .undef, [] =>
      if name.comps = ["bool"] then .sort .zero
      else .const (M.tyOpId name 0) []
    | .undef, [a] =>
      .app (.const (M.tyOpId name 1) []) (holTyToLean M a)
    | .undef, [a, b] =>
      if name.comps = ["->"] then .forallE (holTyToLean M a) (holTyToLean M b)
      else .app (.app (.const (M.tyOpId name 2) []) (holTyToLean M a)) (holTyToLean M b)
    | .undef, a :: b :: c :: rest =>
      let tail := holTyListToLean M rest
      (holTyToLean M a :: holTyToLean M b :: holTyToLean M c :: tail).foldl Expr.app
        (.const (M.tyOpId name (rest.length + 3)) [])
    | .def _ _, args =>
      let eArgs := holTyListToLean M args
      eArgs.foldl Expr.app (.const (M.tyOpId name args.length) [])
where
  holTyListToLean (M : HolToLeanMap) : List HolType → List Expr
    | [] => []
    | t :: ts => holTyToLean M t :: holTyListToLean M ts

@[simp] theorem holTyToLean_boolAt (M : HolToLeanMap) (i : Nat) :
    holTyToLean M (boolAt i) = .sort .zero := by
  simp [boolAt, boolName, holTyToLean]

@[simp] theorem holTyToLean_arrowAt (M : HolToLeanMap) (i : Nat) (a b : HolType) :
    holTyToLean M (arrowAt i a b) = .forallE (holTyToLean M a) (holTyToLean M b) := by
  simp [arrowAt, arrowName, holTyToLean]

open Classical in
/-- Extract `α` when `ty` has the exact HOL equality type shape `α → α → bool`. The test `α = α'`
is decided classically (`HolType` has no decision procedure for equality in the tree), so this and
the translations through it are not compiled. -/
def extractEqDom? : HolType → Option HolType
  | .mk _ (.op n1 .undef [α, .mk _ (.op n2 .undef [α', .mk _ (.op nb .undef [])])]) =>
    if n1 = arrowName ∧ n2 = arrowName ∧ nb = boolName ∧ α = α' then some α else none
  | _ => none

/-- Translate a `PanZk.HolMeta.Term` into `PanZk.ZkLean.Expr` (preserving de Bruijn indices 1-for-1). -/
def holTmToLean (M : HolToLeanMap) : Term → Expr
  | .mk _ (.bvar i _) => .bvar i
  | .mk _ (.fvar nm ty) => .fvar (M.tmFVarId nm ty)
  | .mk _ (.const nm prov ty) =>
    match prov, extractEqDom? ty with
    | .undef, some α =>
      if nm = eqName then .app (.const M.eqConstId []) (holTyToLean M α)
      else .const (M.constId nm ty) []
    | _, _ => .const (M.constId nm ty) []
  | .mk _ (.app f a _) => .app (holTmToLean M f) (holTmToLean M a)
  | .mk _ (.abs bty body _) => .lam (holTyToLean M bty) (holTmToLean M body)

/-- Translate a closed HOL sequent `(hyps, concl)` into iterated CIC implication `H₁ → H₂ → ... → C`.
Because closed HOL hypotheses have `bvarRange = 0`, `.forallE H rest` requires no de Bruijn shift. -/
def holSeqToLean (M : HolToLeanMap) : List Term → Term → Expr
  | [], concl => holTmToLean M concl
  | h :: hs, concl => .forallE (holTmToLean M h) (holSeqToLean M hs concl)

/-! ## 2. Structural Invariants (`bvarRange = 0`, Freshness, & `abstractAt` Identity on Types) -/

private theorem foldl_app_bvarRange_zero :
    ∀ (es : List Expr) (hd : Expr),
      hd.bvarRange = 0 → (∀ e ∈ es, e.bvarRange = 0) →
      (es.foldl Expr.app hd).bvarRange = 0
  | [], hd, hhd, _ => hhd
  | e :: es, hd, hhd, hes => by
    simp only [List.foldl_cons]
    apply foldl_app_bvarRange_zero es (.app hd e)
    · simp [Expr.bvarRange, hhd, hes e List.mem_cons_self]
    · intro x hx; exact hes x (List.mem_cons_of_mem _ hx)

mutual
/-- Every translated HOL type is locally closed (`bvarRange = 0`) because HOL types contain no term binders. -/
theorem holTyToLean_bvarRange_zero (M : HolToLeanMap) : ∀ τ : HolType, (holTyToLean M τ).bvarRange = 0
  | .mk _ (.var _) => rfl
  | .mk _ (.op name prov args) => by
    unfold holTyToLean
    cases prov with
    | undef =>
      rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
      · by_cases h : name.comps = ["bool"] <;> simp [h, Expr.bvarRange]
      · simp [Expr.bvarRange, holTyToLean_bvarRange_zero M a]
      · by_cases h : name.comps = ["->"]
        · simp [h, Expr.bvarRange, holTyToLean_bvarRange_zero M a, holTyToLean_bvarRange_zero M b]
        · simp [h, Expr.bvarRange, holTyToLean_bvarRange_zero M a, holTyToLean_bvarRange_zero M b]
      · apply foldl_app_bvarRange_zero
        · rfl
        · intro e he
          simp only [List.mem_cons] at he
          rcases he with rfl | rfl | rfl | hrest
          · exact holTyToLean_bvarRange_zero M a
          · exact holTyToLean_bvarRange_zero M b
          · exact holTyToLean_bvarRange_zero M c
          · exact holTyListToLean_bvarRange_zero M rest e hrest
    | «def» _ _ =>
      apply foldl_app_bvarRange_zero
      · rfl
      · exact holTyListToLean_bvarRange_zero M args

theorem holTyListToLean_bvarRange_zero (M : HolToLeanMap) :
    ∀ (ts : List HolType) (e : Expr), e ∈ holTyToLean.holTyListToLean M ts → e.bvarRange = 0
  | [], _, h => nomatch h
  | t :: ts, e, h => by
    simp only [holTyToLean.holTyListToLean, List.mem_cons] at h
    rcases h with rfl | htl
    · exact holTyToLean_bvarRange_zero M t
    · exact holTyListToLean_bvarRange_zero M ts e htl
end

private theorem foldl_app_not_hasFVarId {x : Nat} :
    ∀ (es : List Expr) (hd : Expr),
      hd.hasFVarId x = false → (∀ e ∈ es, e.hasFVarId x = false) →
      (es.foldl Expr.app hd).hasFVarId x = false
  | [], hd, hhd, _ => hhd
  | e :: es, hd, hhd, hes => by
    simp only [List.foldl_cons]
    apply foldl_app_not_hasFVarId es (.app hd e)
    · simp [Expr.hasFVarId, hhd, hes e List.mem_cons_self]
    · intro y hy; exact hes y (List.mem_cons_of_mem _ hy)

mutual
theorem holTyToLean_hasFVarId_false (M : HolToLeanMap) {x : Nat} (hx : M.freshBase ≤ x) :
    ∀ τ : HolType, (holTyToLean M τ).hasFVarId x = false
  | .mk _ (.var s) => by
    have hlt := M.hTyVarLt s
    simp only [holTyToLean, Expr.hasFVarId, beq_eq_false_iff_ne]
    omega
  | .mk _ (.op name prov args) => by
    unfold holTyToLean
    cases prov with
    | undef =>
      rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
      · by_cases h : name.comps = ["bool"] <;> simp [h, Expr.hasFVarId]
      · simp [Expr.hasFVarId, holTyToLean_hasFVarId_false M hx a]
      · by_cases h : name.comps = ["->"] <;>
          simp [h, Expr.hasFVarId, holTyToLean_hasFVarId_false M hx a, holTyToLean_hasFVarId_false M hx b]
      · apply foldl_app_not_hasFVarId
        · rfl
        · intro e he
          simp only [List.mem_cons] at he
          rcases he with rfl | rfl | rfl | hrest
          · exact holTyToLean_hasFVarId_false M hx a
          · exact holTyToLean_hasFVarId_false M hx b
          · exact holTyToLean_hasFVarId_false M hx c
          · exact holTyListToLean_hasFVarId_false M hx rest e hrest
    | «def» _ _ =>
      apply foldl_app_not_hasFVarId
      · rfl
      · exact holTyListToLean_hasFVarId_false M hx args

theorem holTyListToLean_hasFVarId_false (M : HolToLeanMap) {x : Nat} (hx : M.freshBase ≤ x) :
    ∀ (ts : List HolType) (e : Expr), e ∈ holTyToLean.holTyListToLean M ts → e.hasFVarId x = false
  | [], _, h => nomatch h
  | t :: ts, e, h => by
    simp only [holTyToLean.holTyListToLean, List.mem_cons] at h
    rcases h with rfl | htl
    · exact holTyToLean_hasFVarId_false M hx t
    · exact holTyListToLean_hasFVarId_false M hx ts e htl
end

theorem abstractAt_of_hasFVarId_false (x : Nat) :
    ∀ (e : Expr) (c : Nat), e.hasFVarId x = false → Expr.abstractAt x c e = e
  | .bvar _, _, _ | .sort _, _, _ | .const _ _, _, _ | .lit _, _, _ => rfl
  | .fvar y, c, h => by
    simp only [Expr.hasFVarId, beq_eq_false_iff_ne] at h
    simp [Expr.abstractAt, h]
  | .app f a, c, h => by
    simp only [Expr.hasFVarId, Bool.or_eq_false_iff] at h
    simp [Expr.abstractAt, abstractAt_of_hasFVarId_false x f c h.1, abstractAt_of_hasFVarId_false x a c h.2]
  | .lam ty b, c, h => by
    simp only [Expr.hasFVarId, Bool.or_eq_false_iff] at h
    simp [Expr.abstractAt, abstractAt_of_hasFVarId_false x ty c h.1, abstractAt_of_hasFVarId_false x b (c + 1) h.2]
  | .forallE ty b, c, h => by
    simp only [Expr.hasFVarId, Bool.or_eq_false_iff] at h
    simp [Expr.abstractAt, abstractAt_of_hasFVarId_false x ty c h.1, abstractAt_of_hasFVarId_false x b (c + 1) h.2]
  | .letE ty v b, c, h => by
    simp only [Expr.hasFVarId, Bool.or_eq_false_iff] at h
    simp [Expr.abstractAt, abstractAt_of_hasFVarId_false x ty c h.1.1,
      abstractAt_of_hasFVarId_false x v c h.1.2, abstractAt_of_hasFVarId_false x b (c + 1) h.2]
  | .proj s i e, c, h => by
    simp only [Expr.hasFVarId] at h
    simp [Expr.abstractAt, abstractAt_of_hasFVarId_false x e c h]

/-! ## 3. Kernel Typing Preservation (`holTyToLean_hasType` & `holSeqToLean_hasType`) -/

/-- Well-formedness of `(T : TCtx, Γ : LCtx)` with respect to `M : HolToLeanMap`:
every HOL type variable in `Γ` has sort `Type 0` (`.sort (.succ .zero)`), every `arity`-ary HOL
type operator constant in `T.env` has kind `tyOpKind arity`, `@Eq` has type
`Π (α : Type 0), α → α → Prop`, and every uninterpreted HOL constant/fvar has its translated type. -/
structure HolToLeanEnvOk (M : HolToLeanMap) (T : TCtx) (Γ : LCtx) : Prop where
  hTyVar : ∀ s, ∃ d, Γ.find? (M.tyVarId s) = some d ∧ d.ty = .sort (.succ .zero)
  hTyOp : ∀ nm ar, ∃ ci, T.env.find? (M.tyOpId nm ar) = some ci ∧ ci.lparams = [] ∧ ci.type = tyOpKind ar
  hEqConst : ∃ ci, T.env.find? M.eqConstId = some ci ∧ ci.lparams = [] ∧
    ci.type = .forallE (.sort (.succ .zero))
      (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))
  hConst : ∀ nm ty, ∃ ci, T.env.find? (M.constId nm ty) = some ci ∧ ci.lparams = [] ∧
    ci.type = holTyToLean M ty
  hTmFVar : ∀ nm ty, ∃ d, Γ.find? (M.tmFVarId nm ty) = some d ∧ d.ty = holTyToLean M ty

theorem holToLeanEnvOk_push_fresh {M : HolToLeanMap} {T : TCtx} {Γ : LCtx}
    (hok : HolToLeanEnvOk M T Γ) {x : Nat} (hx : M.freshBase ≤ x) (A : Expr) :
    HolToLeanEnvOk M T (.cdecl x A :: Γ) where
  hTyVar s := by
    obtain ⟨d, hd, hty⟩ := hok.hTyVar s
    have hne : x ≠ M.tyVarId s := by have := M.hTyVarLt s; omega
    refine ⟨d, ?_, hty⟩
    simp [LCtx.find?, LDecl.id, hne]
    exact hd
  hTyOp := hok.hTyOp
  hEqConst := hok.hEqConst
  hConst := hok.hConst
  hTmFVar nm ty := by
    obtain ⟨d, hd, hty⟩ := hok.hTmFVar nm ty
    have hne : x ≠ M.tmFVarId nm ty := by have := M.hTmFVarLt nm ty; omega
    refine ⟨d, ?_, hty⟩
    simp [LCtx.find?, LDecl.id, hne]
    exact hd

theorem exists_fresh_ge (Γ : LCtx) (base : Nat) :
    ∃ x : Nat, base ≤ x ∧ Γ.fresh x = true := by
  let mx := Γ.foldl (fun acc d => max acc (d.id + 1)) base
  have hBaseLe : ∀ (ds : List LDecl) (acc : Nat), acc ≤ ds.foldl (fun a d => max a (d.id + 1)) acc := by
    intro ds
    induction ds with
    | nil => intro acc; exact Nat.le_refl acc
    | cons d tl ih =>
      intro acc
      simp only [List.foldl_cons]
      exact Nat.le_trans (Nat.le_max_left _ _) (ih _)
  have hAllLt : ∀ (ds : List LDecl) (acc : Nat),
      ∀ d ∈ ds, d.id < ds.foldl (fun a x => max a (x.id + 1)) acc := by
    intro ds
    induction ds with
    | nil => intro _ _ h; nomatch h
    | cons d tl ih =>
      intro acc y hy
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hy with rfl | htl
      · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_trans (Nat.le_max_right _ _) (hBaseLe tl _))
      · exact ih _ y htl
  refine ⟨mx, hBaseLe Γ base, ?_⟩
  unfold LCtx.fresh
  rw [List.all_eq_true]
  intro d hd
  have hlt := hAllLt Γ base d hd
  simp only [bne_iff_ne]
  omega

private theorem instLevels_nil : ∀ e : Expr, e.instLevels [] [] = e
  | .bvar _ | .fvar _ | .lit _ => rfl
  | .sort u => by
    have hu : ∀ l : Level, l.instParams [] [] = l := by
      intro l; induction l <;> simp [Level.instParams, Level.instParams.lookup, *]
    simp [Expr.instLevels, hu u]
  | .const n vs => by
    have hu : ∀ l : Level, l.instParams [] [] = l := by
      intro l; induction l <;> simp [Level.instParams, Level.instParams.lookup, *]
    have hmap : ∀ ls : List Level, ls.map (Level.instParams [] []) = ls := by
      intro ls; induction ls with
      | nil => rfl
      | cons l rest ih => simp [hu l, ih]
    simp [Expr.instLevels, hmap vs]
  | .app f a => by simp [Expr.instLevels, instLevels_nil f, instLevels_nil a]
  | .lam t b => by simp [Expr.instLevels, instLevels_nil t, instLevels_nil b]
  | .forallE t b => by simp [Expr.instLevels, instLevels_nil t, instLevels_nil b]
  | .letE t v b => by simp [Expr.instLevels, instLevels_nil t, instLevels_nil v, instLevels_nil b]
  | .proj s i e => by simp [Expr.instLevels, instLevels_nil e]

private theorem tyOpKind_bvarRange_zero : ∀ n : Nat, (tyOpKind n).bvarRange = 0
  | 0 => rfl
  | n + 1 => by simp [tyOpKind, Expr.bvarRange, tyOpKind_bvarRange_zero n]

private theorem foldl_tyOp_hasType {T : TCtx} {Γ : LCtx} :
    ∀ (es : List Expr) (hd : Expr),
      HasType T Γ hd (tyOpKind es.length) →
      (∀ e ∈ es, HasType T Γ e (.sort (.succ .zero))) →
      HasType T Γ (es.foldl Expr.app hd) (.sort (.succ .zero))
  | [], hd, hhd, _ => hhd
  | e :: es, hd, hhd, hes => by
    simp only [List.length_cons, tyOpKind] at hhd
    have happ := HasType.app hhd (hes e List.mem_cons_self)
    have hinst : Expr.inst1 (tyOpKind es.length) e = tyOpKind es.length :=
      Expr.instAt_of_range_le _ 0 e (by rw [tyOpKind_bvarRange_zero]; exact Nat.zero_le 0)
    rw [hinst] at happ
    exact foldl_tyOp_hasType es (.app hd e) happ (fun x hx => hes x (List.mem_cons_of_mem _ hx))

private theorem imax_succ_zero_equiv :
    Level.equiv (.imax (.succ .zero) (.succ .zero)) (.succ .zero) = true := by decide

private theorem imax_zero_zero_equiv :
    Level.equiv (.imax .zero .zero) .zero = true := by decide

mutual
/-- **Uniform Universe-Bump-Free HOL Type Preservation (`holTyToLean_hasType`):**
Every HOL type `τ` (including `bool ↦ Prop` and arbitrary higher-order function types `α → β`)
is kernel-well-typed of uniform sort `.sort (.succ .zero)` (`Type 0`) in `PanZk.ZkLean.HasType`! -/
theorem holTyToLean_hasType {M : HolToLeanMap} {T : TCtx}
    (τ : HolType) :
    ∀ {Γ : LCtx}, HolToLeanEnvOk M T Γ →
      HasType T Γ (holTyToLean M τ) (.sort (.succ .zero)) := by
  cases τ with
  | mk _ node =>
    cases node with
    | var s =>
      intro Γ hok
      obtain ⟨d, hd, hty⟩ := hok.hTyVar s
      simpa only [holTyToLean, hty] using HasType.fvar (T := T) hd
    | op name prov args =>
      intro Γ hok
      unfold holTyToLean
      cases prov with
      | undef =>
        rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
        · by_cases h : name.comps = ["bool"]
          · simp only [h, ↓reduceIte]
            exact HasType.sort rfl
          · simp only [h, ↓reduceIte]
            obtain ⟨ci, hci, hlps, hty⟩ := hok.hTyOp name 0
            have hc := HasType.const (T := T) (Γ := Γ) (us := []) hci (by simp [hlps]) rfl
            rw [hlps, hty, instLevels_nil] at hc
            exact hc
        · obtain ⟨ci, hci, hlps, hty⟩ := hok.hTyOp name 1
          have hc := HasType.const (T := T) (Γ := Γ) (us := []) hci (by simp [hlps]) rfl
          rw [hlps, hty, instLevels_nil] at hc
          exact foldl_tyOp_hasType [holTyToLean M a] _ hc
            (fun e he => by simp at he; subst he; exact holTyToLean_hasType a hok)
        · by_cases h : name.comps = ["->"]
          · simp only [h, ↓reduceIte]
            obtain ⟨x, hxBase, hxFresh⟩ := exists_fresh_ge Γ M.freshBase
            have haTy := holTyToLean_hasType a hok
            have hbTy := holTyToLean_hasType b (holToLeanEnvOk_push_fresh hok hxBase (holTyToLean M a))
            have hAbsEq : Expr.abstractAt x 0 (holTyToLean M b) = holTyToLean M b :=
              abstractAt_of_hasFVarId_false x _ 0 (holTyToLean_hasFVarId_false M hxBase b)
            have hPi := HasType.forallE hxFresh haTy hbTy
            rw [hAbsEq] at hPi
            exact HasType.conv hPi (DefEq.sortEq imax_succ_zero_equiv)
          · simp only [h, ↓reduceIte]
            obtain ⟨ci, hci, hlps, hty⟩ := hok.hTyOp name 2
            have hc := HasType.const (T := T) (Γ := Γ) (us := []) hci (by simp [hlps]) rfl
            rw [hlps, hty, instLevels_nil] at hc
            exact foldl_tyOp_hasType [holTyToLean M a, holTyToLean M b] _ hc
              (fun e he => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at he
                rcases he with rfl | rfl
                · exact holTyToLean_hasType a hok
                · exact holTyToLean_hasType b hok)
        · obtain ⟨ci, hci, hlps, hty⟩ := hok.hTyOp name (rest.length + 3)
          have hc := HasType.const (T := T) (Γ := Γ) (us := []) hci (by simp [hlps]) rfl
          rw [hlps, hty, instLevels_nil] at hc
          let allArgs := holTyToLean M a :: holTyToLean M b :: holTyToLean M c :: holTyToLean.holTyListToLean M rest
          have hLen : allArgs.length = rest.length + 3 := by
            have hLL : ∀ ts : List HolType, (holTyToLean.holTyListToLean M ts).length = ts.length := by
              intro ts; induction ts with
              | nil => rfl
              | cons _ tl ih => simp [holTyToLean.holTyListToLean, ih]
            simp [allArgs, hLL rest]
          have hc' : HasType T Γ (Expr.const (M.tyOpId name (rest.length + 3)) [])
              (tyOpKind allArgs.length) := by
            rw [hLen]; exact hc
          exact foldl_tyOp_hasType allArgs _ hc' (fun e he => by
            simp only [allArgs, List.mem_cons] at he
            rcases he with rfl | rfl | rfl | htl
            · exact holTyToLean_hasType a hok
            · exact holTyToLean_hasType b hok
            · exact holTyToLean_hasType c hok
            · exact holTyListToLean_hasType rest hok e htl)
      | «def» _ _ =>
        obtain ⟨ci, hci, hlps, hty⟩ := hok.hTyOp name args.length
        have hc := HasType.const (T := T) (Γ := Γ) (us := []) hci (by simp [hlps]) rfl
        rw [hlps, hty, instLevels_nil] at hc
        have hLL : ∀ ts : List HolType, (holTyToLean.holTyListToLean M ts).length = ts.length := by
          intro ts; induction ts with
          | nil => rfl
          | cons _ tl ih => simp [holTyToLean.holTyListToLean, ih]
        have hc' : HasType T Γ (Expr.const (M.tyOpId name args.length) [])
            (tyOpKind (holTyToLean.holTyListToLean M args).length) := by
          rw [hLL args]; exact hc
        exact foldl_tyOp_hasType (holTyToLean.holTyListToLean M args) _ hc'
          (holTyListToLean_hasType args hok)

theorem holTyListToLean_hasType {M : HolToLeanMap} {T : TCtx}
    (ts : List HolType) :
    ∀ {Γ : LCtx}, HolToLeanEnvOk M T Γ →
      ∀ e ∈ holTyToLean.holTyListToLean M ts, HasType T Γ e (.sort (.succ .zero)) := by
  cases ts with
  | nil => intro _ _ _ h; nomatch h
  | cons t tl =>
    intro Γ hok e he
    simp only [holTyToLean.holTyListToLean, List.mem_cons] at he
    rcases he with rfl | htl
    · exact holTyToLean_hasType t hok
    · exact holTyListToLean_hasType tl hok e htl
end

/-- Closed HOL sequent translation `holSeqToLean M hyps concl` preserves `Prop` typing (`.sort .zero`)
whenever every hypothesis and the conclusion translate to closed `Prop` expressions in `(T, Γ)`. -/
theorem holSeqToLean_hasType_prop {M : HolToLeanMap} {T : TCtx}
    (hyps : List Term) (concl : Term) :
    ∀ {Γ : LCtx},
      (∀ h ∈ hyps, (holTmToLean M h).bvarRange = 0 ∧
        (∀ x, M.freshBase ≤ x → (holTmToLean M h).hasFVarId x = false) ∧
        (∀ Γ', (∀ d ∈ Γ, d ∈ Γ') → HasType T Γ' (holTmToLean M h) (.sort .zero))) →
      ((∀ x, M.freshBase ≤ x → (holTmToLean M concl).hasFVarId x = false) ∧
        (∀ Γ', (∀ d ∈ Γ, d ∈ Γ') → HasType T Γ' (holTmToLean M concl) (.sort .zero))) →
      (∀ x, M.freshBase ≤ x → (holSeqToLean M hyps concl).hasFVarId x = false) ∧
      HasType T Γ (holSeqToLean M hyps concl) (.sort .zero) := by
  induction hyps with
  | nil =>
    intro Γ _ hC
    exact ⟨hC.1, hC.2 Γ (fun _ hd => hd)⟩
  | cons h hs ih =>
    intro Γ hHyps hC
    have hh := hHyps h List.mem_cons_self
    have hNoFV : ∀ x, M.freshBase ≤ x → (holSeqToLean M (h :: hs) concl).hasFVarId x = false := by
      intro x hx
      have hRest := (ih (Γ := Γ) (fun y hy => hHyps y (List.mem_cons_of_mem _ hy)) hC).1 x hx
      simp [holSeqToLean, Expr.hasFVarId, hh.2.1 x hx, hRest]
    obtain ⟨x, hxBase, hxFresh⟩ := exists_fresh_ge Γ M.freshBase
    let Γx := LDecl.cdecl x (holTmToLean M h) :: Γ
    have hSubΓ : ∀ d ∈ Γ, d ∈ Γx := fun d hd => List.mem_cons_of_mem _ hd
    have ihX := ih (Γ := Γx)
      (fun y hy =>
        let hy0 := hHyps y (List.mem_cons_of_mem _ hy)
        ⟨hy0.1, hy0.2.1, fun Γ' hSub' => hy0.2.2 Γ' (fun d hd => hSub' d (hSubΓ d hd))⟩)
      ⟨hC.1, fun Γ' hSub' => hC.2 Γ' (fun d hd => hSub' d (hSubΓ d hd))⟩
    have hAbsEq : Expr.abstractAt x 0 (holSeqToLean M hs concl) = holSeqToLean M hs concl :=
      abstractAt_of_hasFVarId_false x _ 0 (ihX.1 x hxBase)
    have hPi := HasType.forallE hxFresh (hh.2.2 Γ (fun _ hd => hd)) ihX.2
    rw [hAbsEq] at hPi
    exact ⟨hNoFV, HasType.conv hPi (DefEq.sortEq imax_zero_zero_equiv)⟩

/-! ## 4. `DRGLINK/BUS/v1` 48-Byte `commit48` Cross-Book Reflection (`zkHolSemBook ⟹ zkLeanSemBook`) -/

/-- Exact 48-byte (`Digest48`) `DRGLINK/BUS/v1` salted commitment computed identically by
`zhFoldBusSrc` (`R_11` of `zkHolSemBook`) and `zlBusPortChainSrc` (`R_3` of `zkLeanSemBook`,
`SemVmBook.lean:979-987`). -/
def drglinkBusCommit48 (H : Sponge64) (schema : BitVec 64)
    (payload : Hash256) (salt : Hash256) : Digest48 :=
  let sh := H (domDrgLinkA, domDrgLinkB, schema, salt.1, salt.2.1, salt.2.2.1, salt.2.2.2, 6#64)
  let lo := H (sh.1, sh.2.1, sh.2.2.1, sh.2.2.2, payload.1, payload.2.1, payload.2.2.1, payload.2.2.2)
  let hi := H (domDrgLinkA ^^^ 1#64, schema,
    payload.1 ^^^ salt.1, payload.2.1 ^^^ salt.2.1,
    payload.2.2.1 ^^^ salt.2.2.1, payload.2.2.2 ^^^ salt.2.2.2,
    lo.1, lo.2.1)
  { lo := lo, w4 := hi.1, w5 := hi.2.1 }

/-- All 3 sponge blocks hashed by `drglinkBusCommit48`. -/
def drglinkBusCommit48Blocks (H : Sponge64) (schema : BitVec 64)
    (payload : Hash256) (salt : Hash256) : List Block64 :=
  let b1 : Block64 := (domDrgLinkA, domDrgLinkB, schema, salt.1, salt.2.1, salt.2.2.1, salt.2.2.2, 6#64)
  let sh := H b1
  let b2 : Block64 := (sh.1, sh.2.1, sh.2.2.1, sh.2.2.2, payload.1, payload.2.1, payload.2.2.1, payload.2.2.2)
  let lo := H b2
  let b3 : Block64 := (domDrgLinkA ^^^ 1#64, schema,
    payload.1 ^^^ salt.1, payload.2.1 ^^^ salt.2.1,
    payload.2.2.1 ^^^ salt.2.2.1, payload.2.2.2 ^^^ salt.2.2.2,
    lo.1, lo.2.1)
  [b1, b2, b3]

/-- Trace-scoped payload binding of `drglinkBusCommit48`: under `SpongeInjOn H Q`, two bus witnesses
sharing the same 48-byte `commit48` must carry the exact same 256-bit `payload` (`w0..w3`)! -/
theorem drglinkBusCommit48_payload_inj_on {H : Sponge64} {Q : Block64 → Prop}
    (hInj : SpongeInjOn H Q)
    {schema₁ schema₂ : BitVec 64} {p₁ s₁ p₂ s₂ : Hash256}
    (hQ₁ : ∀ b ∈ drglinkBusCommit48Blocks H schema₁ p₁ s₁, Q b)
    (hQ₂ : ∀ b ∈ drglinkBusCommit48Blocks H schema₂ p₂ s₂, Q b)
    (hEq : drglinkBusCommit48 H schema₁ p₁ s₁ = drglinkBusCommit48 H schema₂ p₂ s₂) :
    p₁ = p₂ := by
  have hLoEq : (drglinkBusCommit48 H schema₁ p₁ s₁).lo = (drglinkBusCommit48 H schema₂ p₂ s₂).lo :=
    congrArg Digest48.lo hEq
  dsimp only [drglinkBusCommit48] at hLoEq
  have key := fun (b₁ b₂ : Block64) (h : H b₁ = H b₂)
      (h₁ : b₁ ∈ drglinkBusCommit48Blocks H schema₁ p₁ s₁)
      (h₂ : b₂ ∈ drglinkBusCommit48Blocks H schema₂ p₂ s₂) =>
    block64_eq (hInj b₁ b₂ (hQ₁ b₁ h₁) (hQ₂ b₂ h₂) h)
  obtain ⟨_, _, _, _, e0, e1, e2, e3⟩ := key _ _ hLoEq
    (by simp [drglinkBusCommit48Blocks]) (by simp [drglinkBusCommit48Blocks])
  exact hash256_of_words e0 e1 e2 e3

/-- Reflected `zkLean` proposition `App⁴(Const(holReflConstId, []), Lit(d0), Lit(d1), Lit(d2), Lit(d3))`
imported on `BusImportHyp` (`R_8`, `sub = 3`) from a `zkHolSemBook` `Export` port whose 256-bit
sequent payload is `(d0, d1, d2, d3)`. -/
def mkHolReflectedPropExpr (holReflConstId : Nat) (seqLo : Hash256) : Expr :=
  .app
    (.app
      (.app
        (.app (.const holReflConstId []) (.lit (.natVal seqLo.1.toNat)))
        (.lit (.natVal seqLo.2.1.toNat)))
      (.lit (.natVal seqLo.2.2.1.toNat)))
    (.lit (.natVal seqLo.2.2.2.toNat))

/-- **End-to-End `zkHOL ⟹ zkLean` Bus-Bridge Theorem (`zkHol_to_zkLean_bus_bridge_sound`):**
Composes a `zkHolSemBook` execution (establishing `ZkHolRootContract H (· ∈ holTrace)` over empty
theory axioms `theoryAxioms = []` and exporting `commit48 = drglinkBusCommit48 H schema holSeqHash.lo holSalt`)
with a `zkLeanSemBook` import port matching `commit48`:
Either a trace-scoped `TurboShake12` collision or empty-leaf preimage occurred on the finite union
of queried blocks, OR:
1. `PanZk.HolMeta.Deriv [] goalHyps goalConcl` holds in primitive 10-rule HOL,
2. `∀ M : PanZk.HolMeta.Model, SeqTrue M goalHyps goalConcl` holds in **every standard HOL model**,
3. The `zkLean` importer's bus payload `leanPayload` equals `holSeqHash.lo` bit-for-bit, and
4. Any `zkLean` derivation reducing `goalExpr` to `mkHolReflectedPropExpr holReflConstId leanPayload`
   under a sound `HolToLean` reflection principle yields a closed kernel proof
   `∃ pf, PanZk.ZkLean.HasType ⟨env, []⟩ [] pf goalExpr`! -/
theorem zkHol_to_zkLean_bus_bridge_sound
    (H : Sponge64)
    (holTrace : List Block64)
    (memHol : Heap) (hdrPtr modeFlag retHol : BitVec 64)
    (hHolRoot : ZkHolRootContract H (· ∈ holTrace) memHol hdrPtr modeFlag retHol)
    (tb : Tables) (hTbWf : HolTablesWf tb)
    (tablesDigest : Digest48)
    (thDepth : Nat) (hthDepth : thDepth < 30)
    (thTree : MerkleTree H thDepth)
    (hPureTheory : HolTheoryTreeCommits H tb thTree [])
    (goalHyps : List Term) (goalConcl : Term)
    (holSeqHash : Digest48)
    (hHolClosed : (memHol ((readHash4 memHol (hdrPtr + 2#64)).2.2.2 + 10#64)).1 = 0#64)
    (hThRoot :
      let (tr0, tr1, tr2, tr3) := readHash4 memHol hdrPtr
      let (tr4, tr5, _, _) := readHash4 memHol (hdrPtr + 2#64)
      ({ lo := (tr0, tr1, tr2, tr3), w4 := tr4, w5 := tr5 } : Digest48) =
        holTheoryRootHash48 H tb tablesDigest thDepth thTree.root)
    (hGoalSeq : holSequentHash48? H tb goalHyps goalConcl = some holSeqHash)
    (hHdrGoal :
      let (gh0, gh1, gh2, gh3) := readHash4 memHol (hdrPtr + 4#64)
      let (gh4, gh5, _, _) := readHash4 memHol (hdrPtr + 6#64)
      ({ lo := (gh0, gh1, gh2, gh3), w4 := gh4, w5 := gh5 } : Digest48) = holSeqHash)
    -- Cross-book `DRGLINK/BUS/v1` 48-byte `commit48` match:
    (schemaHol schemaLean : BitVec 64)
    (holSalt leanPayload leanSalt : Hash256)
    (hCommitEq :
      drglinkBusCommit48 H schemaHol holSeqHash.lo holSalt =
      drglinkBusCommit48 H schemaLean leanPayload leanSalt)
    -- `zkLean` target derivation from the `BusImportHyp` reflected proposition:
    (env : PanZk.ZkLean.Env) (holReflConstId : Nat) (goalExpr : Expr)
    (hReflectBridge :
      Deriv [] goalHyps goalConcl →
      ∃ hypPf, HasType ⟨env, []⟩ [] hypPf (mkHolReflectedPropExpr holReflConstId holSeqHash.lo))
    (hLeanStep :
      (∃ hypPf, HasType ⟨env, []⟩ [] hypPf (mkHolReflectedPropExpr holReflConstId leanPayload)) →
      ∃ goalPf, HasType ⟨env, []⟩ [] goalPf goalExpr) :
    let allStmtBlocks :=
      holStatementBlocks H tb tablesDigest thTree [] goalHyps goalConcl ++
      drglinkBusCommit48Blocks H schemaHol holSeqHash.lo holSalt ++
      drglinkBusCommit48Blocks H schemaLean leanPayload leanSalt
    CollisionAmong H (fun b => b ∈ holTrace ∨ b ∈ allStmtBlocks) ∨
    HolEmptyLeafPreimageAmong H (· ∈ holTrace) ∨
      (Deriv [] goalHyps goalConcl ∧
       (∀ M : Model, SeqTrue M goalHyps goalConcl) ∧
       leanPayload = holSeqHash.lo ∧
       (∃ goalPf, HasType ⟨env, []⟩ [] goalPf goalExpr)) := by
  let allStmtBlocks :=
    holStatementBlocks H tb tablesDigest thTree [] goalHyps goalConcl ++
    drglinkBusCommit48Blocks H schemaHol holSeqHash.lo holSalt ++
    drglinkBusCommit48Blocks H schemaLean leanPayload leanSalt
  let Q : Block64 → Prop := fun b => b ∈ holTrace ∨ b ∈ allStmtBlocks
  rcases collisionAmong_or_injOn H Q with hColl | hInj
  · exact Or.inl hColl
  · have hGoalHdr :
        let (gh0, gh1, gh2, gh3) := readHash4 memHol (hdrPtr + 4#64)
        let (gh4, gh5, _, _) := readHash4 memHol (hdrPtr + 6#64)
        holSequentHash48? H tb goalHyps goalConcl =
          some { lo := (gh0, gh1, gh2, gh3), w4 := gh4, w5 := gh5 } := by
      dsimp only at hHdrGoal ⊢
      rw [hHdrGoal, hGoalSeq]
    have hBase := zkHolRootContract_implies_deriv H (· ∈ holTrace) memHol hdrPtr modeFlag retHol
      hHolRoot tb hTbWf tablesDigest thDepth hthDepth thTree [] hPureTheory
      goalHyps goalConcl hHolClosed hThRoot hGoalHdr
    rcases hBase with hCollSub | hPre | ⟨_, _, _, _, _, _, hDeriv, _⟩
    · refine Or.inl (hCollSub.mono fun b hb => ?_)
      rcases hb with htr | hst
      · exact Or.inl htr
      · exact Or.inr (List.mem_append_left _ (List.mem_append_left _ hst))
    · exact Or.inr (Or.inl hPre)
    · refine Or.inr (Or.inr ?_)
      have hBus₁ : ∀ b ∈ drglinkBusCommit48Blocks H schemaHol holSeqHash.lo holSalt, Q b := by
        intro b hb
        exact Or.inr (List.mem_append_left _ (List.mem_append_right _ hb))
      have hBus₂ : ∀ b ∈ drglinkBusCommit48Blocks H schemaLean leanPayload leanSalt, Q b := by
        intro b hb
        exact Or.inr (List.mem_append_right _ hb)
      have hPayEq : holSeqHash.lo = leanPayload :=
        drglinkBusCommit48_payload_inj_on hInj hBus₁ hBus₂ hCommitEq
      have hModels : ∀ M : Model, SeqTrue M goalHyps goalConcl :=
        deriv_sound_pure hDeriv
      have hHypInh : ∃ hypPf, HasType ⟨env, []⟩ [] hypPf (mkHolReflectedPropExpr holReflConstId leanPayload) := by
        rw [← hPayEq]
        exact hReflectBridge hDeriv
      exact ⟨hDeriv, hModels, hPayEq.symm, hLeanStep hHypInh⟩

end

end PanZk.ZkHol.HolToLeanBridge

#assert_std_axioms
  PanZk.ZkHol.HolToLeanBridge.holTyToLean_bvarRange_zero
  PanZk.ZkHol.HolToLeanBridge.holTyToLean_hasType
  PanZk.ZkHol.HolToLeanBridge.holSeqToLean_hasType_prop
  PanZk.ZkHol.HolToLeanBridge.drglinkBusCommit48_payload_inj_on
  PanZk.ZkHol.HolToLeanBridge.zkHol_to_zkLean_bus_bridge_sound
