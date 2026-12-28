/-
Axiom gate for `scripts/check_lean_spec_lock.py --axioms`.

Run from a Lean package root after it is built:

    lake env lean --run <repo>/scripts/lean_axiom_gate/AxiomGate.lean <RootModule>[,<RootModule>...] [<prefix>...]

Imports the root modules, then reads every theorem owned by a module whose name starts with one of
the prefixes (default: the root modules' first components) and looks up its axiom closure. The
closure comes from `exportedAxiomsExt`, the table `lake` writes into each `.olean`, so this is the
same set `#print axioms` prints, without re-walking proof terms. Fails if any theorem depends on
anything outside `propext`, `Classical.choice`, `Quot.sound` (so `sorryAx` and
`Lean.ofReduceBool`, the axiom behind `native_decide`, both fail it).
-/
module
import Lean
import all Lean.Util.CollectAxioms

open Lean

def allowed : NameSet := NameSet.empty
  |>.insert ``propext |>.insert ``Classical.choice |>.insert ``Quot.sound

def ownedBy (env : Environment) (prefixes : List String) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some idx =>
    let m := (env.header.moduleNames[idx.toNat]!).toString
    prefixes.any fun p => m == p || m.startsWith (p ++ ".")
  | none => false

public def main (args : List String) : IO UInt32 := do
  let root :: rest := args
    | IO.eprintln "usage: AxiomGate <RootModule>[,<RootModule>...] [<module prefix>...]"; return 2
  let roots := (root.splitOn ",").map String.toName
  let prefixes := if rest.isEmpty then (roots.map (·.getRoot.toString)).eraseDups else rest
  initSearchPath (← findSysroot)
  let env ← importModules (roots.toArray.map fun m => { module := m }) {} (trustLevel := 1024)
  -- importModules leaves extension states uninitialized with loadExts := false.
  -- Use the per-module tables it did import, exactly as exportedAxiomsExt.addImportedFn
  -- would. Initializing every extension would execute unrelated module initializers.
  let ext := exportedAxiomsExt.toEnvExtension.getState (asyncMode := .mainOnly) env
  let s : ExportedAxiomsState := { importedModuleEntries := ext.importedEntries }
  let owned := env.constants.toList.filterMap fun (n, info) =>
    if info matches .thmInfo _ && ownedBy env prefixes n then some n else none
  -- One shared cache across every theorem: precomputed entries where the olean has them,
  -- otherwise the same walk `#print axioms` does.
  let results := CollectAxioms.runM (env.setExporting false) do
    owned.mapM fun n => return (n, ← CollectAxioms.collectAndGet s.find? n)
  let checked := results.length
  let bad := (results.filterMap fun (n, axs) =>
    let off := axs.filter fun a => !allowed.contains a
    if off.isEmpty then none else some (n, off)).toArray
  IO.println s!"axiom-gate {roots.length} root(s): {checked} theorems under {prefixes}, {bad.size} with disallowed axioms"
  for (n, off) in bad.qsort (fun a b => Name.lt a.1 b.1) do
    IO.println s!"  DISALLOWED {n}: {off.toList}"
  if checked == 0 then
    IO.eprintln "axiom-gate: no theorems found; wrong root or prefix"
    return 3
  return if bad.isEmpty then 0 else 1
