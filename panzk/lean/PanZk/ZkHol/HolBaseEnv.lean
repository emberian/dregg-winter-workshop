-- SPDX-License-Identifier: AGPL-3.0-or-later
import Lean
import PanZk.ZkHol.HolDataSrc
import PanZk.ZkHol.HolToLean
import PanZk.ZkLean.TypeCheckCert

/-!
# An environment of `PanZk.ZkLean` with HOL's base

`givenEnv` declares what is taken as given, twenty statements that hold of Lean's own types: equality and its five facts (`HolToLean.eqEnv`), a choice function and its property,
subtypes with three facts, the natural numbers with three. `baseEnv` has after them the connectives of HOL4's `bool` and its first data types as definitions, and HOL4's
base axioms (`HolBase.axioms`) as theorems (`iAx`). They are the declarations of `HolBaseSrc` and `HolDataSrc`, translated by `base_decls%`, which
is not trusted: `HolBaseSound.baseEnv_checked` runs the certificate checker of `PanZk.ZkLean` on each in turn, and `HolBaseSound.ax_proved` is what
that says of an axiom, that it has a proof in the environment before it.
-/

namespace PanZk.ZkHol.HolBaseEnv

open PanZk.ZkLean
open PanZk.ZkHol.HolToLean

set_option autoImplicit false

/-! ## Numbers -/

abbrev iCh : Nat := 7
abbrev iN : Nat := 36
abbrev iZero : Nat := 37
abbrev iSuc : Nat := 38
abbrev iT : Nat := 10
abbrev iF : Nat := 11
abbrev iNot : Nat := 12
abbrev iImp : Nat := 13
abbrev iAnd : Nat := 14
abbrev iOr : Nat := 15
abbrev iAll : Nat := 16
abbrev iEx : Nat := 17
/-- The declaration `i` of `HolDataSrc`. -/
abbrev iData (i : Nat) : Nat := 42 + i
/-- The axiom `HolBase.axioms[i]`. -/
abbrev iAx (i : Nat) : Nat := 200 + i
/-- The numbers of axioms, of `bool` and of the data types. -/
abbrev nBool : Nat := 13
abbrev nData : Nat := 28

/-- The kit of `eqEnv`. -/
abbrev baseKit : Kit := constKit 1 2 3 4 5 6

/-! ## The declarations, translated -/

section Translate
open Lean Meta Elab

private abbrev src (s : String) : Name := .str `PanZk.ZkHol.HolBaseSrc s

/-- The declarations of `HolDataSrc` before its axioms. -/
def dataNames : List String :=
  ["holEx1", "holO", "holOneOne", "holOnto", "holP", "holTy", "holAbs", "holRep", "holEl", "itQ", "holItself", "itAbs", "itRep", "itEl", "oneQ", "holOne",
    "oneEl", "pairR", "pairQ", "holProd", "prodEl", "pairQ_pair", "holPair", "holFst", "holSnd", "inlR", "inrR", "sumQ", "holSum", "sumEl", "sumQ_inl",
    "sumQ_inr", "holInl", "holInr", "holIsl", "holIsr", "holOutl", "holOutr", "sumRec", "noneR", "someR", "optQ", "holOption", "optQ_none", "optQ_some",
    "holNone", "holSome", "holIsSome", "holIsNone", "optRec", "holMap", "sub1", "tran", "ap1", "untrue", "rep_ok", "abs_of", "abs_inj", "pair_cases",
    "pair_inj", "pair_cong", "fst_pair", "snd_pair", "sum_cases", "inl_inj", "inr_inj", "inl_inr", "rec_inl", "rec_inr", "opt_cases", "some_inj",
    "none_some", "rec_none", "rec_some"]

/-- The declarations in order, with their numbers. -/
private def table : List (Name × Nat) :=
  [("holT", iT), ("holF", iF), ("holNot", iNot), ("holImp", iImp), ("holAnd", iAnd), ("holOr", iOr), ("holAll", iAll),
    ("holEx", iEx), ("sym", 20), ("ext2", 21), ("truth", 22), ("em", 23)].map (fun p => (src p.1, p.2)) ++
  ((List.range nBool).map fun i => (src s!"ax{i}", iAx i)) ++ (dataNames.zipIdx.map fun (s, i) => (src s, iData i)) ++
  (List.range nData).map fun i => (src s!"dx{i}", iAx (nBool + i))

/-- The arguments of the theorems, as constants. -/
private def givens : List (Name × Nat) :=
  [(`E, 1), (`rf, 2), (`mp, 3), (`cg, 4), (`fx, 5), (`px, 6), (`ch, iCh), (`cs, 8), (`sb, 30), (`mk, 31), (`vl, 32), (`vm, 33), (`vp, 34), (`vi, 35),
    (`N, iN), (`nz, iZero), (`ns, iSuc), (`ni, 39), (`nn, 40), (`nd, 41)]

private def numOf (n : Name) : Option Nat := (table ++ givens).lookup n

/-- Read just the leading givens. Specialize as we go so later binder types refer to the same
constants in every declaration, even when the declarations take different subsets. -/
private def givensOf (ty : Lean.Expr) : Array (Name × Lean.Expr) := Id.run do
  let mut ty := ty
  let mut args := #[]
  for (n, _) in givens do
    let .forallE m t b _ := ty | break
    if m == n then
      args := args.push (n, t)
      ty := b.instantiate1 (Lean.mkConst n)
  return args

private def givenArgs (ty : Lean.Expr) : Array Lean.Expr :=
  (givensOf ty).map fun g => Lean.mkConst g.1

private def qLevel : Lean.Level → MetaM Lean.Expr
  | .zero => return Lean.mkConst ``PanZk.ZkLean.Level.zero
  | .succ l => return mkApp (Lean.mkConst ``PanZk.ZkLean.Level.succ) (← qLevel l)
  | l => throwError "level {l}"

private def qConst (n : Name) : MetaM Lean.Expr := do
  let some i := numOf n | throwError "constant {n}"
  return mkApp2 (Lean.mkConst ``PanZk.ZkLean.Expr.const) (mkNatLit i) (← mkListLit (Lean.mkConst ``PanZk.ZkLean.Level) [])

private partial def qExpr (e : Lean.Expr) : MetaM Lean.Expr := do
  let bin (c : Name) (a b : Lean.Expr) : MetaM Lean.Expr := return mkApp2 (Lean.mkConst c) (← qExpr a) (← qExpr b)
  -- a declaration is applied to the constants of `givens` that it takes wherever it occurs
  if let .const n _ := e.getAppFn then
    -- a proof that Lean has moved out of a definition goes back
    if n.isInternalDetail then
      let some v := (← getConstInfo n).value? (allowOpaque := true) | throwError "{n} has no value"
      return ← qExpr (v.beta e.getAppArgs)
    unless (givens.lookup n).isSome do
      let gs := givenArgs (← getConstInfo n).type
      let as := e.getAppArgs
      unless as.extract 0 gs.size == gs do throwError "{n} at other arguments: {e}"
      return ← (as.extract gs.size as.size).foldlM (fun f a => return mkApp2 (Lean.mkConst ``PanZk.ZkLean.Expr.app) f (← qExpr a)) (← qConst n)
  match e with
  | .bvar i => return mkApp (Lean.mkConst ``PanZk.ZkLean.Expr.bvar) (mkNatLit i)
  | .sort l => return mkApp (Lean.mkConst ``PanZk.ZkLean.Expr.sort) (← qLevel l)
  | .const n _ => qConst n
  | .app f a => bin ``PanZk.ZkLean.Expr.app f a
  | .lam _ t b _ => bin ``PanZk.ZkLean.Expr.lam t b
  | .forallE _ t b _ => bin ``PanZk.ZkLean.Expr.forallE t b
  | .letE _ t v b _ => return mkApp3 (Lean.mkConst ``PanZk.ZkLean.Expr.letE) (← qExpr t) (← qExpr v) (← qExpr b)
  | .mdata _ e => qExpr e
  | _ => throwError "expression {e}"

/-- The list of `Decl`s of `table`. -/
elab "base_decls%" : term => Term.withSynthesize do
  let ds ← table.mapM fun (n, i) => do
    let info ← getConstInfo n
    let some v := info.value? (allowOpaque := true) | throwError "{n} has no value"
    let gs := givenArgs info.type
    let c := match info with
      | .thmInfo _ => ``Decl.thm
      | _ => ``Decl.defn
    return mkApp4 (Lean.mkConst c) (mkNatLit i) (← mkListLit (Lean.mkConst ``Nat) []) (← qExpr (← instantiateForall info.type gs)) (← qExpr (v.beta gs))
  mkListLit (Lean.mkConst ``Decl) ds

/-- Collect the types from the declarations that use each given, in the receiver's fixed order. -/
elab "given_types%" : term => Term.withSynthesize do
  let mut types : List (Name × Lean.Expr) := []
  for (decl, _) in table do
    for (n, t) in givensOf (← getConstInfo decl).type do
      if let some prev := types.lookup n then
        unless prev == t do throwError "inconsistent type for {n} in {decl}"
      else
        types := (n, t) :: types
  let mut out := #[]
  for (n, i) in givens do
    let some t := types.lookup n | throwError "no declaration takes {n}"
    out := out.push (← mkAppM ``Prod.mk #[mkNatLit i, ← qExpr t])
  mkListLit (← mkAppM ``Prod #[Lean.mkConst ``Nat, Lean.mkConst ``PanZk.ZkLean.Expr]) out.toList

end Translate

/-! ## What is given -/

def givenTypes : List (Nat × Expr) := given_types%

/-- The first six are the statements about equality that `HolToLean` is about. -/
theorem givenTypes_eq : (givenTypes.take 6).map (fun g => (⟨g.1, [], g.2, .thm (.bvar 0)⟩ : ConstInfo)) = eqEnv.consts := by decide +kernel

/-- Declared, with nothing for a proof. -/
def givenEnv : Env := { eqEnv with consts := givenTypes.map fun g => ⟨g.1, [], g.2, .thm (.bvar 0)⟩ }

def baseDecls : List Decl := base_decls%

/-! ## Checking them -/

def infoOf : Decl → ConstInfo
  | .defn n lps ty v => ⟨n, lps, ty, .defn v⟩
  | .thm n lps ty v => ⟨n, lps, ty, .thm v⟩
  | _ => default

/-- The environment before the declaration `i`. No two declarations have one number, so the order does not matter to the kernel; the checks below read the first
ones most, and look for them from the front. -/
def envBefore (i : Nat) : Env :=
  { givenEnv with consts := givenEnv.consts ++ (baseDecls.take i).map infoOf }

def baseEnv : Env := envBefore baseDecls.length

/-- The checker accepts the declaration `i` after those before it, with the certificate `c`. -/
def accepts (i : Nat) (c : ValCert) : Bool := (checkDecl (envBefore i) (baseDecls.getD i default) (.val c)).isSome

section Certificates
open Lean Elab

deriving instance ToExpr for PanZk.ZkLean.Lit
deriving instance ToExpr for PanZk.ZkLean.Level
deriving instance ToExpr for PanZk.ZkLean.Expr
deriving instance ToExpr for TyCert, ConvCert
deriving instance ToExpr for ValCert

/-- The certificate that the prover finds. The kernel does not run the search, which costs it several times what the check does. -/
elab "cert_of%" i:num : term => do
  let found := match baseDecls.getD i.getNat default with
    | .defn _ lps ty v | .thm _ lps ty v => Prover.valueC (envBefore i.getNat) lps 400 ty v
    | _ => none
  let some c := found | throwError "no certificate for declaration {i.getNat}"
  return ShareCommon.shareCommon' (toExpr c)

end Certificates

end PanZk.ZkHol.HolBaseEnv
