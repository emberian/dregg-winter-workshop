-- SPDX-License-Identifier: AGPL-3.0-or-later
import Lean

/-! Export the subgraph reachable from named theorems, including private proofs.
Used by scripts/proof_paths.py. Keep internal names for edges, and report the
user-facing names that olean-audit uses for matching its baseline. -/

open Lean

namespace OleanAudit.Paths

private def signature (env : Environment) (n : Name) (i : ConstantInfo) : IO Json := do
  let ctx : Core.Context :=
    { fileName := "<paths>", fileMap := default, maxRecDepth := 8192, maxHeartbeats := 0 }
  let action : MetaM Json := do
    let fmt ← Meta.ppExpr i.type
    let axs ← collectAxioms n
    let other := axs.filter fun a => ![ ``propext, ``Classical.choice, ``Quot.sound ].contains a
    unless other.isEmpty do throwError "{n} depends on {other}"
    return Json.mkObj [("type", toJson (fmt.pretty 110)), ("axioms", toJson (axs.map toString))]
  return (← (Meta.MetaM.run' action).toIO ctx { env }).1

/-- Traverse each constant once across all roots. Inductives carry their constructors,
so predicate fields in the type of a record constructor are visible even when the
proof does not use the corresponding projection. -/
def exportGraph (env : Environment) (roots : Array Name) (out : IO.FS.Handle) : IO Unit := do
  let mut todo := roots
  let mut seen : NameSet := {}
  let mut idx := 0
  while idx < todo.size do
    let n := todo[idx]!
    idx := idx + 1
    if seen.contains n then continue
    seen := seen.insert n
    let some i := env.find? n | throw <| IO.userError s!"missing declaration: {n}"
    let modName := (env.getModuleIdxFor? n).map fun m => env.header.moduleNames[m.toNat]!
    let tys := i.type.getUsedConstants
    let rest := match i.value? (allowOpaque := true) with
      | some v => v.getUsedConstants
      | none => i.getUsedConstantsAsSet.toList.toArray.filter fun x => !tys.contains x && x != n
    let kind := match i with
      | .thmInfo _ => "proof"
      | .inductInfo _ | .recInfo _ => "formation"
      | _ => "value"
    let mut sig := Json.null
    if roots.contains n then
      unless i matches .thmInfo _ do throw <| IO.userError s!"expected a theorem: {n}"
      sig ← signature env n i
    let fields := match getStructureInfo? env n with
      | some info => info.fieldInfo.map fun (f : StructureFieldInfo) => f.projFn.toString
      | none => #[]
    out.putStrLn <| (toJson (#[toJson n.toString, toJson (privateToUserName n).toString,
      toJson (modName.map toString), toJson kind, toJson (tys.map toString),
      toJson (rest.map toString), sig, toJson fields] : Array Json)).compress
    for d in tys do unless seen.contains d do todo := todo.push d
    for d in rest do unless seen.contains d do todo := todo.push d

end OleanAudit.Paths
