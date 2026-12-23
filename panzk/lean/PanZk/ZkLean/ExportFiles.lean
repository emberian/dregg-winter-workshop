-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkLean.LeanExport

/-!
# PanZk.ZkLean.ExportFiles — what the programs that export statements have in common

Which constants of a module are private, a theorem at given arguments, the files a statement is written to, and the check that ZkLean
refuses a proof offered for a statement that is not its own. The programs are `ZkLean*Emit.lean`. Nothing here is trusted.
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

end PanZk.ZkLean.ExportFiles
