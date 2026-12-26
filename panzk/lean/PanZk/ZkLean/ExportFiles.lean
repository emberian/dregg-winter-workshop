-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkLean.LeanExport
import PanZk.ZkLean.EnvExport

/-!
# PanZk.ZkLean.ExportFiles — what the programs that export statements have in common

Which constants of a module are private, a theorem at given arguments, the files a statement is written to, the check that ZkLean
refuses a proof offered for a statement that is not its own, and an exported environment as Lean source (`envSource`). The programs are `ZkLean*Emit.lean`. Nothing here is trusted.
-/

namespace PanZk.ZkLean.ExportFiles

open Lean
open PanZk.ZkLean.SlabEmit PanZk.ZkLean.SlabEmit.Prover PanZk.ZkLean.LeanExport

/-- Every definition and theorem of the namespaces `Proofs` in `of`. -/
def privNames (lenv : Environment) (of : List Name) : List Name :=
  let all := lenv.constants.fold (init := #[]) fun acc n ci =>
    if of.any (fun m => (m ++ `Proofs).isPrefixOf n) &&
        (ci matches .defnInfo _ | .thmInfo _) then acc.push n else acc
  (all.qsort (fun a b => a.toString < b.toString)).toList

def ok {α : Type} (what : String) : Except String α → IO α
  | .ok a => pure a
  | .error e => throw (IO.userError s!"{what}: {e}")

def idOf (x : Exported) (n : Name) : IO Nat :=
  match x.order.find? (·.1 == n) with
  | some (_, i) => pure i
  | none => throw (IO.userError s!"{n} is not declared")

/-- Write a file, or with `check` compare it with what is there. -/
def put (check : Bool) (path : String) (bytes : ByteArray) : IO Unit := do
  if check then
    unless (← System.FilePath.pathExists path) do throw (IO.userError s!"{path} is missing")
    unless (← IO.FS.readBinFile path).data == bytes.data do
      throw (IO.userError s!"{path} differs from the Lean export")
  else
    IO.FS.writeBinFile path bytes

/-- `ZLNAMES` v1: the ZkLean id of every declared constant of an interface. -/
def zlnames (x : Exported) : String :=
  s!"ZLNAMES 1\n{x.order.size}\n" ++ String.join (x.order.toList.map (fun (n, i) => s!"{n} {i}\n"))

/-- `ZLPUB` v1: the public words of a statement. -/
def zlpub (f : Flat) : String :=
  s!"ZLPUB 1\npubio {f.pubIo.size}" ++ String.join (f.pubIo.toList.map (fun v => s!" {v}")) ++ "\n"

/-- `t` under its first binders, with `args` for them. -/
def instantiate (t : Lean.Expr) (args : Array Lean.Expr) : Lean.Expr :=
  (args.foldl (fun t _ => t.bindingBody!) t).instantiateRev args

/-- The statement and proof of the private theorem `thm` of `ns` at `args`. -/
def instanceOf (lenv : Environment) (ns : Name) (thm : String) (args : Array Lean.Expr) : IO (Lean.Expr × Lean.Expr) := do
  let n := ns ++ `Proofs ++ thm.toName
  let some (.thmInfo t) := lenv.find? n | throw (IO.userError s!"no theorem {n}")
  return (instantiate t.type args, Lean.mkAppN (.const n []) args)

/-- ZkLean finds no certificate for `pf` at `goal`. -/
def refuse (lenv : Environment) (iface priv : List Name) (what : String) (goal pf : Lean.Expr) (fuel : Nat := 60) : IO Unit := do
  let x ← ok s!"export forged ({what})" (exportTerm lenv iface priv goal pf fuel)
  match PanZk.ZkLean.Prover.proveM x.env [] fuel [] x.proof x.goal with
  | some _ => throw (IO.userError s!"ZkLean accepted {what}")
  | none => IO.println s!"{what}: refused"

/-- An interface file without the line that names the head. -/
def headless (face : String) : List String := (face.splitOn "\n").filter (!·.startsWith "head ")

/-- Reuse the kernel exporter with the declarations already written. A private name becomes
a reference to an earlier declaration in the prover's file. The sealed interface prevents
the exporter from silently adding any other constant. -/
def lowerClosed (lenv : Lean.Environment) (st : LeanExport.St)
    (lps : List Lean.Name) (e : Lean.Expr) : Except String ZExpr :=
  ((trExpr (LParams.ofNames lps) [] 0 e).run (lenv, { priv := [] })).run' st

/-- Build only the public prefix tables (`L`, `E`, `F`, `pubIo`) matching `flattenRows` byte-for-byte,
without running `proveFlat`. -/
def emitPubPrefix (env : PanZk.ZkLean.Env) (goal : ZExpr) (pubSpecs : Array PubSpec) :
    Except String Flat := do
  let pre : PanZk.ZkLean.SlabEmit.Prover.M (Nat × Nat × Nat) := do
    let _ ← lvlRow .zero
    for spec in pubSpecs do let _ ← pubRow spec env
    let s ← get
    let g ← exprRow goal
    modify fun s => { s with sealed := true }
    return (s.L.size, s.E.size, g)
  let ((ifaceL, ifaceE, goalH), st) ← pre.run {}
  let pubL := st.L.size
  let pubE := st.E.size
  let pubF := st.pubRows.size
  let bitsL := max 1 (ceilLog2 pubL)
  let bitsE := max 1 (ceilLog2 (pubE + 1))
  let bitsF := max 1 (ceilLog2 (pubF + 1))
  let sh : PanZk.ZkLean.SlabEmit.ZkLeanShape := ⟨bitsL, bitsE, bitsF, pubL, pubE, pubF⟩
  let pubRows := st.pubRows.map (·.map (resolve pubF))
  let pubIo := (st.L.extract 0 pubL).flatten ++ (st.E.extract 0 pubE).flatten ++
    (pubRows.extract 0 pubF).flatten ++ #[goalH]
  return ⟨sh, st.L, st.E, pubRows, #[], #[], #[], pubIo, ifaceL, ifaceE, pubF⟩

/-- The exporter's state with the constants of `base` declared and no more to come. -/
def closedSt (base : Exported) : LeanExport.St :=
  { ids := base.order.foldl (fun m (n, i) => m.insert n i) {}, order := base.order, sealed := true }

/-- The `lean4export` 0.1.4 text of the environment `base`, the private declarations that the proofs need, and the statements with their proofs as theorems
`exportNs.NAME`. A receiver's prover compiles them ([`ZoleanDerivationCompiler`] in Rust). -/
def proofsExport (lenv : Lean.Environment) (base : Exported) (priv : List Lean.Name) (exportNs : Lean.Name) (stmtGoals : Array (String × Lean.Expr × Lean.Expr)) :
    IO String := do
  let mut privOrdered : Array Lean.Name := #[]
  let mut privSeen : Std.HashSet Lean.Name := {}
  for (_, _, pf) in stmtGoals do
    let cl ← ok "privClosure" (privClosure lenv priv pf)
    for n in cl do
      unless privSeen.contains n do
        privSeen := privSeen.insert n
        privOrdered := privOrdered.push n
  let closed := closedSt base
  let mut nextId : Nat := base.order.foldl (fun m (_, i) => max m i) 0 + 1
  let mut fullConsts := base.env.consts
  let mut extended := closed
  for n in privOrdered do
    let (lps, ty, val, isThm) ← match lenv.find? n with
      | some (.defnInfo dv) => pure (dv.levelParams, dv.type, dv.value, false)
      | some (.thmInfo tv) => pure (tv.levelParams, tv.type, tv.value, true)
      | _ => throw (IO.userError s!"private {n} is not a def or thm")
    let zty ← ok s!"lower ty {n}" (lowerClosed lenv extended lps ty)
    let zv ← ok s!"lower val {n}" (lowerClosed lenv extended lps val)
    let cid := nextId
    nextId := nextId + 1
    extended := { extended with ids := extended.ids.insert n cid, order := extended.order.push (n, cid) }
    let lpIds := List.range lps.length
    let kind := if isThm then PanZk.ZkLean.ConstKind.thm zv else PanZk.ZkLean.ConstKind.defn zv
    fullConsts := ⟨cid, lpIds, zty, kind⟩ :: fullConsts
  for (name, goal, pf) in stmtGoals do
    let expName := exportNs ++ name.toName
    let zgoal ← ok s!"lower stmt goal {name}" (lowerClosed lenv closed [] goal)
    let zpf ← ok s!"lower stmt proof {name}" (lowerClosed lenv extended [] pf)
    let cid := nextId
    nextId := nextId + 1
    extended := { extended with ids := extended.ids.insert expName cid, order := extended.order.push (expName, cid) }
    fullConsts := ⟨cid, [], zgoal, PanZk.ZkLean.ConstKind.thm zpf⟩ :: fullConsts
  let fullEnv : PanZk.ZkLean.Env := { base.env with consts := fullConsts }
  let (expText, _) ← ok "export the proofs" (PanZk.ZkLean.EnvExport.exportEnv fullEnv extended.order.toList)
  return expText

/-! ## An environment as Lean source

A module that says what an exported environment means has the environment as terms (`PanZk.ZkLean.AgileVerifierEnv`). `envSource` writes them, and
`putEnvSource` puts them in the module's file. -/

/-- The parts of a constant's name after the module that has it, run together: `TmLit` for `PanZk.ZkLean.AgileVerifier.Tm.lit`. `other` has the names
of those that are called something else. -/
def shortName (other : List (Name × String)) (n : Name) : String :=
  match other.lookup n with
  | some s => s
  | none =>
    let parts := if (`PanZk.ZkLean).isPrefixOf n then n.components.drop 3 else n.components
    String.join (parts.map (·.toString.capitalize))

partial def levelSource : ZLevel → String
  | .zero => ".zero"
  | .succ l => s!"(.succ {levelSource l})"
  | .max a b => s!"(.max {levelSource a} {levelSource b})"
  | .imax a b => s!"(.imax {levelSource a} {levelSource b})"
  | .param n => s!"(.param {n})"

def listSource (l : List String) : String := s!"[{", ".intercalate l}]"

/-- A term in the notation of such a file: `Pi`, `L`, `v` and `⬝`, with `k` for a constant at no universes. As an argument (`arg`) it is in brackets,
unless it is one word. -/
partial def exprSource (name : Nat → String) (arg : Bool) (e : ZExpr) : String :=
  let sub := exprSource name true
  let br (s : String) := if arg then s!"({s})" else s
  match e with
  | .bvar i => br s!"v {i}"
  | .fvar x => br s!".fvar {x}"
  | .sort .zero => "propS"
  | .sort (.succ .zero) => "typeS"
  | .sort u => br s!".sort {levelSource u}"
  | .const c [] => br s!"k {name c}"
  | .const c us => br s!".const {name c} {listSource (us.map levelSource)}"
  | .app f a => br s!"{exprSource name (f matches .lam .. | .forallE .. | .letE ..) f} ⬝ {sub a}"
  | .lam t b => br s!"L {sub t} {sub b}"
  | .forallE t b => br s!"Pi {sub t} {sub b}"
  | .letE t x b => br s!".letE {sub t} {sub x} {sub b}"
  | .lit (.natVal n) => br s!".lit (.natVal {n})"
  | .proj s i e => br s!".proj {name s} {i} {sub e}"

/-- `s` after `start` in lines of at most 148 characters, broken at spaces, with `indent` before each but the first. -/
def fill (start indent s : String) : String := Id.run do
  let mut out := start
  let mut col := start.length
  for w in s.splitOn " " do
    let n := w.length
    if col == start.length then (out, col) := (out ++ w, col + n)
    else if col + 1 + n ≤ 148 then (out, col) := (out ++ " " ++ w, col + 1 + n)
    else (out, col) := (out ++ "\n" ++ indent ++ w, indent.length + n)
  return out

/-- The declarations of `x` before `below`, which is another module's: a number `iX` for the name of each, the value `xBody` of each definition, and the
list `entries`, newest first, which ends with `rest`. -/
def envSource (x : Exported) (below : List ConstInfo) (rest : String) (other : List (Name × String) := []) : Except String String := do
  let consts := x.env.consts
  let own := consts.take (consts.length - below.length)
  unless own ++ below == consts do throw s!"the environment does not start with {rest}"
  let names := x.order.toList.map fun (n, i) => (i, shortName other n)
  let short (c : Nat) := (names.lookup c).getD s!"?{c}"
  let name (c : Nat) := "i" ++ short c
  let body (c : Nat) := (short c).decapitalize ++ "Body"
  for ci in consts do
    let s := name ci.name
    if (consts.filter (name ·.name == s)).length != 1 then throw s!"{s} is the name of two constants"
  let abbrevs := (own.map (·.name)).toArray.qsort (· < ·) |>.toList.map fun c => s!"@[match_pattern] abbrev {name c} : Nat := {c}\n"
  let bodies := own.reverse.filterMap fun ci => match ci.kind with
    | .defn e => some (fill "" "  " s!"def {body ci.name} : Expr := {exprSource name false e}" ++ "\n")
    | _ => none
  let kind (c : Nat) : ConstKind → String
    | .defn _ => s!".defn {body c}"
    | .thm e => s!".thm {exprSource name true e}"
    | .induct i => s!".induct ⟨{i.nparams}, {i.nindices}, {listSource (i.ctors.map name)}, {listSource (i.block.map name)}, {i.isRec}, {levelSource i.resultLevel}, {i.fieldProp}⟩"
    | .ctor i k p f => s!".ctor {name i} {k} {p} {f}"
    | .recursor r =>
      let rules := r.rules.map fun u => s!"⟨{name u.ctor}, {u.nfields}, {exprSource name true u.rhs}⟩"
      s!".recursor ⟨{name r.ind}, {r.nparams}, {r.nmotives}, {r.nminors}, {r.nindices}, {listSource rules}, {r.largeElim}⟩"
  let entries := own.map fun ci => fill "   " "     " s!"⟨{name ci.name}, {ci.lparams}, {exprSource name true ci.type}, {kind ci.name ci.kind}⟩"
  return "/-! ## Names -/\n\n" ++ String.join abbrevs ++ "\n/-! ## Declarations -/\n\n" ++
    "local notation \"Pi\" => Expr.forallE\nlocal notation \"L\" => Expr.lam\nlocal notation \"v\" => Expr.bvar\nlocal infixl:90 \" ⬝ \" => Expr.app\n\n" ++
    "/-! The values of the definitions. -/\n\n" ++ String.join bodies ++
    "\n/-- The declarations, newest first. -/\ndef entries : List ConstInfo :=\n  [" ++ ((",\n".intercalate entries).drop 3).toString ++ s!"] ++ {rest}\n"

/-- Put what `envSource` wrote in the file `path`, from its heading of names to its `env`. With `check`, it must be there. -/
def putEnvSource (check : Bool) (path source : String) : IO Unit := do
  let (start, stop) := ("/-! ## Names -/\n", "\ndef env : Env :=")
  let text ← IO.FS.readFile path
  let [before, after] := text.splitOn start | throw (IO.userError s!"{path} has no one heading of names")
  let _ :: after@(_ :: _) := after.splitOn stop | throw (IO.userError s!"{path} has no env")
  put check path (before ++ source ++ stop ++ stop.intercalate after).toUTF8

end PanZk.ZkLean.ExportFiles
