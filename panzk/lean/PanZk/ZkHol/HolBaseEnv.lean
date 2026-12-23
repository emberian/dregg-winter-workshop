-- SPDX-License-Identifier: AGPL-3.0-or-later
import Lean
import PanZk.ZkHol.HolBaseSrc
import PanZk.ZkHol.HolToLean
import PanZk.ZkLean.TypeCheckCert

/-!
# An environment of `PanZk.ZkLean` with HOL's base

`choiceEnv` declares equality and its five facts (`HolToLean.eqEnv`), a choice function and its property. `baseEnv` has
after them the connectives of HOL4's `bool` as definitions (`iT` to `iEx`) and the thirteen axioms of
`PanZk.HolMeta.BoolDefs` as theorems (`iAx`). They are the declarations of `HolBaseSrc`, translated by `base_decls%`, which
is not trusted: `HolBaseSound.baseEnv_checked` runs the certificate checker of `PanZk.ZkLean` on each in turn, and `HolBaseSound.ax_proved` is what
that says of an axiom, that it has a proof in the environment before it.
-/

namespace PanZk.ZkHol.HolBaseEnv

open PanZk.ZkLean
open PanZk.ZkHol.HolToLean

set_option autoImplicit false

/-! ## Numbers -/

abbrev iCh : Nat := 7
abbrev iCs : Nat := 8
abbrev iT : Nat := 10
abbrev iF : Nat := 11
abbrev iNot : Nat := 12
abbrev iImp : Nat := 13
abbrev iAnd : Nat := 14
abbrev iOr : Nat := 15
abbrev iAll : Nat := 16
abbrev iEx : Nat := 17
/-- The axiom `BoolDefs.axioms[i]`. -/
abbrev iAx (i : Nat) : Nat := 30 + i

/-- The kit of `eqEnv`. -/
abbrev baseKit : Kit := constKit 1 2 3 4 5 6

/-- `Π (α : Type), α → (α → Prop) → α`. -/
def chTy : Expr := .forallE typeE (.forallE (.bvar 0) (.forallE (.forallE (.bvar 1) propE) (.bvar 2)))

/-- `Π (α : Type) (a : α) (P : α → Prop) (x : α), P x → P (ch α a P)`. -/
def csTy : Expr :=
  .forallE typeE <| .forallE (.bvar 0) <| .forallE (.forallE (.bvar 1) propE) <| .forallE (.bvar 2) <|
  .forallE (.app (.bvar 1) (.bvar 0)) <|
  .app (.bvar 2) (.app (.app (.app (.const iCh []) (.bvar 4)) (.bvar 3)) (.bvar 2))

/-- Equality and its facts, and choice: what is taken as given. -/
def choiceEnv : Env :=
  { eqEnv with consts := ⟨iCs, [], csTy, .thm (.bvar 0)⟩ :: ⟨iCh, [], chTy, .thm (.bvar 0)⟩ :: eqEnv.consts }

/-! ## The declarations, translated -/

section Translate
open Lean Meta Elab

private abbrev src (s : String) : Name := .str `PanZk.ZkHol.HolBaseSrc s

/-- The declarations in order, with their numbers. -/
private def table : List (Name × Nat) :=
  [("holT", iT), ("holF", iF), ("holNot", iNot), ("holImp", iImp), ("holAnd", iAnd), ("holOr", iOr), ("holAll", iAll),
    ("holEx", iEx), ("sym", 20), ("ext2", 21), ("truth", 22), ("em", 23)].map (fun p => (src p.1, p.2)) ++
  (List.range 13).map fun i => (src s!"ax{i}", iAx i)

/-- The eight arguments of the theorems, as constants. -/
private def givens : List (Name × Nat) :=
  [(`E, 1), (`rf, 2), (`mp, 3), (`cg, 4), (`fx, 5), (`px, 6), (`ch, iCh), (`cs, iCs)]

private def numOf (n : Name) : Option Nat := (table ++ givens).lookup n

private def qLevel : Lean.Level → MetaM Lean.Expr
  | .zero => return Lean.mkConst ``PanZk.ZkLean.Level.zero
  | .succ l => return mkApp (Lean.mkConst ``PanZk.ZkLean.Level.succ) (← qLevel l)
  | l => throwError "level {l}"

private partial def qExpr (e : Lean.Expr) : MetaM Lean.Expr := do
  let bin (c : Name) (a b : Lean.Expr) : MetaM Lean.Expr := return mkApp2 (Lean.mkConst c) (← qExpr a) (← qExpr b)
  -- a theorem is applied to the eight constants wherever it occurs
  if let .const n _ := e.getAppFn then
    if givens.length ≤ e.getAppNumArgs && (e.getAppArgs.toList.take givens.length) == givens.map (fun g => Lean.mkConst g.1) then
      let rest := e.getAppArgs.toList.drop givens.length
      let some i := numOf n | throwError "constant {n}"
      let head := mkApp2 (Lean.mkConst ``PanZk.ZkLean.Expr.const) (mkNatLit i) (← mkListLit (Lean.mkConst ``PanZk.ZkLean.Level) [])
      return ← rest.foldlM (fun f a => return mkApp2 (Lean.mkConst ``PanZk.ZkLean.Expr.app) f (← qExpr a)) head
  match e with
  | .bvar i => return mkApp (Lean.mkConst ``PanZk.ZkLean.Expr.bvar) (mkNatLit i)
  | .sort l => return mkApp (Lean.mkConst ``PanZk.ZkLean.Expr.sort) (← qLevel l)
  | .const n _ =>
    let some i := numOf n | throwError "constant {n}"
    return mkApp2 (Lean.mkConst ``PanZk.ZkLean.Expr.const) (mkNatLit i) (← mkListLit (Lean.mkConst ``PanZk.ZkLean.Level) [])
  | .app f a => bin ``PanZk.ZkLean.Expr.app f a
  | .lam _ t b _ => bin ``PanZk.ZkLean.Expr.lam t b
  | .forallE _ t b _ => bin ``PanZk.ZkLean.Expr.forallE t b
  | .letE _ t v b _ => return mkApp3 (Lean.mkConst ``PanZk.ZkLean.Expr.letE) (← qExpr t) (← qExpr v) (← qExpr b)
  | .mdata _ e => qExpr e
  | _ => throwError "expression {e}"

/-- The list of `Decl`s of `table`. -/
elab "base_decls%" : term => Term.withSynthesize do
  let gs := (givens.map (fun g => Lean.mkConst g.1)).toArray
  let ds ← table.mapM fun (n, i) => do
    let info ← getConstInfo n
    let some v := info.value? (allowOpaque := true) | throwError "{n} has no value"
    let (c, ty, v) ← match info with
      | .thmInfo _ => pure (``Decl.thm, ← instantiateForall info.type gs, v.beta gs)
      | _ => pure (``Decl.defn, info.type, v)
    return mkApp4 (Lean.mkConst c) (mkNatLit i) (← mkListLit (Lean.mkConst ``Nat) []) (← qExpr ty) (← qExpr v)
  mkListLit (Lean.mkConst ``Decl) ds

end Translate

def baseDecls : List Decl := base_decls%

/-! ## Checking them -/

def infoOf : Decl → ConstInfo
  | .defn n lps ty v => ⟨n, lps, ty, .defn v⟩
  | .thm n lps ty v => ⟨n, lps, ty, .thm v⟩
  | _ => default

/-- The environment before the declaration `i`. -/
def envBefore (i : Nat) : Env :=
  { choiceEnv with consts := ((baseDecls.take i).map infoOf).reverse ++ choiceEnv.consts }

def baseEnv : Env := envBefore baseDecls.length

/-- The checker accepts `d` after `env`, with the certificate that the prover finds. -/
def accepts (env : Env) (d : Decl) : Bool :=
  match d with
  | .defn _ lps ty v | .thm _ lps ty v =>
    match Prover.valueC env lps 400 ty v with
    | some c => (checkDecl env d (.val c)).isSome
    | none => false
  | _ => false

end PanZk.ZkHol.HolBaseEnv
