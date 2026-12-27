import OleanAudit.Checks
import OleanAudit.Paths

/-! # `olean-audit` — theorems that say less than their names

    lake exe olean-audit [flags] <root module>...
    lake exe olean-audit --self-test
    lake exe olean-audit --library-imports M.+
    lake exe olean-audit --paths MODULES ROOTS DEST

The paths mode takes one module or theorem per line, checks the roots' axioms,
and writes their transitive declaration graph as JSON lines. See scripts/proof_paths.py.

A root `M.+` imports the sources on Lake’s source path under `M`, programs (a `main` in the import closure) aside.
Lake builds them via the library glob. A missing build artifact fails the audit. For dependencies
without local sources, the compiled modules on the search path supply the list.
Imports the roots and reports, for every declaration whose
module starts with one of the roots' first components, the statements that hold for a reason other
than the one their name gives:

* `shape[restates-premise]`: every conjunct of the conclusion is a premise or a field of a record it takes;
* `shape[dead-quantifier]`, `shape[constant-function]`, `shape[constant-checker]`,
  `shape[trivial-predicate]`: a definition ignores the input the statement quantifies over;
* `shape[closed-fixture]`: a universal name over one evaluated instance;
* `shape[unlocated-collision]`: `P ∨ Collision H` or `¬ Collision H → P` where `Collision H` is only
  `∃ x y, x ≠ y ∧ H x = H y`: true by counting for a compressing `H`, so the theorem says nothing; also where
  it stands inside a definition of the project that the statement is written with;
* `shape[false-injectivity]`: a premise that a function is injective from more bits to fewer;
* `shape[record-hypothesis]`: a proof-carrying record nothing builds;
* `premise never established`, `premise established only on a trivial instance`: a project predicate
  assumed by a theorem that no declaration concludes and no caller discharges;
* `proof[definitional-claim]`, `proof[unused-hypothesis]`: read off the proof term.

Flags:
* `--scope P`: audit modules under `P` (repeatable; default the roots' first components). Premises
  and producers are looked up across the whole scope.
* `--report P`: print only findings of declarations in modules under `P` (repeatable).
* `--strict-telescopes`: a theorem with several predicate premises needs one shared instance.
* `--coverage`: also list functions whose theorems see only a size, a tag or emptiness.
* `--refute`: try to refute each theorem's premises with `grind` (`--refute-heartbeats N`).
* `--jobs N`, `--json FILE`.
* `--baseline FILE`: fail only on findings whose rule and declaration are not the first two columns of a line of `FILE`; the third is why it is known;
  `--write-baseline FILE` writes those lines.

A finding is a lead: several shapes have honest uses (a projection lemma, an invariant's
preservation step), and the statement decides. -/

open Lean

namespace OleanAudit

structure Args where
  opts : Shape.Opts := { jobs := 8 }
  scope : Array Name := #[]
  report : Array Name := #[]
  baseline : Option String := none
  writeBaseline : Option String := none
  roots : Array Name := #[]

def parseArgs : Args → List String → Except String Args
  | a, [] => .ok a
  | a, "--strict-telescopes" :: r => parseArgs { a with opts.strictTelescopes := true } r
  | a, "--coverage" :: r => parseArgs { a with opts.coverage := true } r
  | a, "--refute" :: r => parseArgs { a with opts.refute := true } r
  | a, "--refute-heartbeats" :: n :: r =>
    match n.toNat? with
    | some k => parseArgs { a with opts.refuteHeartbeats := k } r
    | none => .error s!"--refute-heartbeats {n}: not a number"
  | a, "--jobs" :: n :: r =>
    match n.toNat? with
    | some k => parseArgs { a with opts.jobs := k } r
    | none => .error s!"--jobs {n}: not a number"
  | a, "--json" :: f :: r => parseArgs { a with opts.jsonOut := some f } r
  | a, "--scope" :: p :: r => parseArgs { a with scope := a.scope.push p.toName } r
  | a, "--report" :: p :: r => parseArgs { a with report := a.report.push p.toName } r
  | a, "--baseline" :: f :: r => parseArgs { a with baseline := some f } r
  | a, "--write-baseline" :: f :: r => parseArgs { a with writeBaseline := some f } r
  | a, m :: r => if m.startsWith "--" then .error s!"unknown flag {m}" else
    let root := if m.endsWith ".+" then (m.dropEnd 2).toString.toName.str "+" else m.toName
    parseArgs { a with roots := a.roots.push root } r

structure Result where
  env : Environment
  modules : Array Name
  decls : Nat
  theorems : Nat
  findings : Array (Name × String)
  report : Array String
  gate : Shape.GateResult

unsafe def audit (roots scope : Array Name) (opts : Shape.Opts) : IO Result := do
  enableInitializersExecution
  let env ← Shape.phase "import" <|
    importModules (roots.map fun m => { module := m, importAll := true }) {} (trustLevel := 1024) (loadExts := true)
  let env := env.setExporting false
  let isOurs := inScope env scope
  let decls := env.constants.fold (fun acc n i => if isOurs n then acc.push (n, i) else acc) #[]
  let gate ← Shape.runMeta env (Shape.auditStatements env decls isOurs opts)
  let (probed, log) ← if opts.refute then Shape.auditPremiseProbes env decls isOurs opts else pure (#[], #[])
  return {
    env
    modules := env.header.moduleNames.filter fun m => scope.any (·.isPrefixOf m)
    decls := decls.size
    theorems := decls.foldl (fun n (d, i) => if i matches .thmInfo _ && !isAutoGeneratedDecl env d then n + 1 else n) 0
    findings := (gate.findings ++ probed).qsort fun a b => a.2 < b.2
    report := gate.report.qsort (· < ·) ++ log
    gate }

/-- What the probe `AuditProbe.Slop` must be reported for: a declaration and a part of a finding
that names it, or `-` for a declaration no finding may be about. -/
def slopExpect : List (String × String) :=
  [("settlement_solvent_forever", "shape[restates-premise]"),
   ("pool_hidden_preserved", "shape[restates-premise]"),
   ("Hidden", "shape[trivial-predicate]"),
   ("evalHoM_rel", "shape[dead-quantifier]"),
   ("onlineScaleLookups_bounded", "shape[constant-function]"),
   ("compile_preserves_semantics", "shape[closed-fixture]"),
   ("SoundRules", "trivial instance"),
   ("checker_sound", "shape[vacuous-premises]"),
   ("bridge_sound", "shape[vacuous-premises]"),
   ("bridge_sound", "premises without joint evidence"),
   ("refinement_sound", "shape[vacuous-premises]"),
   ("run_nil", "proof[unused-hypothesis]"),
   ("impl_refines", "proof[definitional-claim]"),
   ("opening_unique", "shape[unlocated-collision]"),
   ("opening_unique_of_no_collision", "shape[unlocated-collision]"),
   ("opening_unique_of_no_pair", "shape[unlocated-collision]"),
   ("batch_settles", "inside AuditProbe.Slop.Opens of AuditProbe.Slop.Settles"),
   ("digest_unique", "shape[false-injectivity]"),
   ("keys_apart", "shape[false-injectivity]"),
   ("settles_some", "shape[chosen-collision]"),
   ("settles_given", "-"),
   ("opens_or_second", "which says only that some block has a second preimage"),
   ("opens_either_second", "which says only that some block has a second preimage"),
   ("solvent_wit", "-"), ("isZero_wit", "-"), ("isOne_wit", "-"), ("encode_length", "-")]

/-- Generate the import list from the same directory as Lake's library glob. Selecting only
built files here would silently miss a new source and could include deleted modules' artifacts.
Keep the search path fallback for libraries whose sources are outside the current project. -/
def modulesUnder (m : Name) (search : List System.FilePath) : IO (Array Name) := do
  -- Lake can put a library under a custom srcDir. The source path can
  -- list the same directory once per target. Lean resolves a namespace
  -- from one compiled root, so two distinct trees must not silently shadow.
  let mut sources := []
  for dir in ("." : System.FilePath) :: (← getSrcSearchPath) do
    let hasModule ← (Lean.modToFilePath dir m "lean").pathExists
    if hasModule || (← (Lean.modToFilePath dir m "").isDir) then
      let path ← IO.FS.realPath dir
      unless sources.contains path do sources := path :: sources
  if sources.length > 1 then
    throw <| IO.userError s!"ambiguous sources for {m}.+ in {sources}"
  let ext := if sources.isEmpty then "olean" else "lean"
  let dirs := if sources.isEmpty then search else sources
  for dir in dirs do
    let base := Lean.modToFilePath dir m ""
    let mut out := if ← (Lean.modToFilePath dir m ext).pathExists then #[m] else #[]
    let mut todo := if ← base.isDir then [(base, m)] else []
    while let (d, n) :: rest := todo do
      todo := rest
      for e in ← d.readDir do
        if ← e.path.isDir then todo := (e.path, n.str e.fileName) :: todo
        else if e.fileName.endsWith ("." ++ ext) then
          out := out.push (n.str (e.fileName.dropEnd (ext.length + 1)).toString)
    unless out.isEmpty do return out.qsort Name.lt
  throw <| IO.userError s!"no modules for {m}.+ in the project or on the search path"

/-- What a line of the baseline is of, its rule and its declaration, and the reason after them. -/
def baselineParts (l : String) : String × String :=
  let parts := l.splitOn "\t"
  ("\t".intercalate (parts.take 2), "\t".intercalate (parts.drop 2))

/-- One finding as a baseline line: its rule and its declaration. -/
def baselineLine (f : Name × String) : String := s!"{Shape.ruleOf f.2}\t{privateToUserName f.1}"

/-- Every module that defines `main` or imports one that does. Two programs cannot be imported
together, so `M.+` leaves these out; each can be audited as a root of its own. -/
partial def programs (mods : Array Name) : IO NameSet := do
  let memo ← IO.mkRef ({} : NameMap Bool)
  let rec go (m : Name) : IO Bool := do
    if let some b := (← memo.get).find? m then return b
    memo.modify (·.insert m false)
    unless mods.contains m do return false
    let (data, region) ← try
      readModuleData (← findOLean m)
    catch e =>
      throw <| IO.userError s!"cannot load {m} for the generated import list: {e}"
    let own := data.constNames.contains `main
    let imports := data.imports.map (·.module)
    let b := own || (← imports.anyM go)
    memo.modify (·.insert m b)
    let _ := region
    return b
  let mut out := {}
  for m in mods do if ← go m then out := out.insert m
  return out

def expandRoots (roots : Array Name) (verbose := true) : IO (Array Name) := do
  let mut out := #[]
  for r in roots do
    let .str m "+" := r | out := out.push r
    let mods ← modulesUnder m (← searchPathRef.get)
    let progs ← programs mods
    if verbose && !progs.isEmpty then
      IO.println s!"olean-audit: left out of {m}.+, audit singly: {" ".intercalate (progs.toList.map toString)}"
    out := out ++ mods.filter (!progs.contains ·)
  return out

/-- The axiom gate and the statement audit share root discovery, including program exclusions. -/
def libraryImports (root : String) : IO (Array Name) := do
  let .ok a := parseArgs {} [root] | throw <| IO.userError s!"invalid library root {root}"
  expandRoots a.roots false

unsafe def selfTest : IO UInt32 := do
  -- In dsig, hide all compiled directories: both independent sources must still be
  -- discovered. A dependent project may have only compiled modules.
  let localProbe ← (Lean.modToFilePath "." `AuditProbe "").isDir
  let search ← if localProbe then pure [] else searchPathRef.get
  let roots ← modulesUnder `AuditProbe search
  -- The audit itself is a program. Its checking library is not.
  let tool ← libraryImports "OleanAudit.+"
  if tool.contains `OleanAudit || !tool.contains `OleanAudit.Checks then
    IO.eprintln s!"[FAIL] incorrect program exclusion: {tool}"
    return 1
  let exported ← libraryImports "AuditProbe.+"
  unless roots == exported do
    IO.eprintln s!"[FAIL] axiom gate import list {exported} differs from AuditProbe sources {roots}"
    return 1
  unless roots.contains `AuditProbe.Clean && roots.contains `AuditProbe.Slop do
    IO.eprintln s!"[FAIL] incomplete AuditProbe.+ source list: {roots}"
    return 1
  let opts : Shape.Opts := { strictTelescopes := true, refute := true, coverage := true, jobs := 4 }
  let slop ← audit #[`AuditProbe.Slop] #[`AuditProbe] opts
  let clean ← audit #[`AuditProbe.Clean] #[`AuditProbe] opts
  let mut bad := 0
  for (d, needle) in slopExpect do
    let about := (slop.findings.filter (·.1 == (`AuditProbe.Slop).str d)).map (·.2)
    let ok := if needle == "-" then about.isEmpty else about.any fun f => (f.splitOn needle).length > 1
    unless ok do
      bad := bad + 1
      IO.eprintln s!"[FAIL] {d}: expected {needle}, got {about}"
  unless slop.report.any (·.startsWith "coverage: AuditProbe.Slop.encode ") do
    bad := bad + 1
    IO.eprintln s!"[FAIL] encode: not reported as covered only by size, got {slop.report}"
  for (_, f) in clean.findings do
    bad := bad + 1
    IO.eprintln s!"[FAIL] clean probe: {f}"
  IO.println s!"olean-audit --self-test: {slopExpect.length + 1} expectations on the slop probe, \
    {clean.theorems} clean theorems, {bad} failures"
  return if bad == 0 then 0 else 1

unsafe def run (a : Args) : IO UInt32 := do
  if a.roots.isEmpty then
    IO.eprintln "usage: olean-audit [flags] <root module>... | --self-test"
    return 2
  let scope := if a.scope.isEmpty then a.roots.map (·.getRoot) else a.scope
  let r ← audit (← expandRoots a.roots) scope a.opts
  let shown := if a.report.isEmpty then r.findings else r.findings.filter (inScope r.env a.report ·.1)
  IO.println s!"olean-audit: {r.modules.size} modules, {r.decls} declarations, {r.theorems} theorems, {shown.size} findings"
  let mut byRule : Std.HashMap String Nat := {}
  for (_, f) in shown do byRule := byRule.alter (Shape.ruleOf f) fun n => some (n.getD 0 + 1)
  for (rule, n) in byRule.toArray.qsort (fun x y => x.2 > y.2) do IO.println s!"  {n}\t{rule}"
  if let some f := a.opts.jsonOut then
    IO.FS.writeFile f ((Shape.findingsJson r.modules r.theorems shown r.gate).compress ++ "\n")
  let lines := (shown.map baselineLine).qsort (· < ·)
  if let some f := a.writeBaseline then
    let was ← if ← System.FilePath.pathExists f then IO.FS.lines f else pure #[]
    let why : Std.HashMap String String := .ofList (was.map baselineParts).toList
    IO.FS.writeFile f ("\n".intercalate (lines.toList.eraseReps.map fun l => s!"{l}\t{why.getD l "unread"}") ++ "\n")
  let known : Std.HashSet String ← match a.baseline with
    | some f => pure (Std.HashSet.ofArray ((← IO.FS.lines f).map (baselineParts · |>.1)))
    | none => pure {}
  let fresh := shown.filter fun f => !known.contains (baselineLine f)
  for (_, f) in fresh do IO.println f
  for l in r.report do IO.println l
  return if fresh.isEmpty then 0 else 1

end OleanAudit

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  if args == ["--self-test"] then return ← OleanAudit.selfTest
  if let ["--library-imports", root] := args then
    let mods ← OleanAudit.libraryImports root
    IO.println (toJson (mods.map Name.toString)).compress
    return 0
  if let ["--paths", mods, roots, dest] := args then
    enableInitializersExecution
    let imports := (← IO.FS.lines mods).map fun m => ({ module := m.toName, importAll := true } : Import)
    let env ← importModules imports {} (loadExts := true)
    let names := (← IO.FS.lines roots).map String.toName
    IO.FS.withFile dest .write fun out => OleanAudit.Paths.exportGraph (env.setExporting false) names out
    return 0
  match OleanAudit.parseArgs {} args with
  | .ok a => OleanAudit.run a
  | .error e => IO.eprintln s!"olean-audit: {e}"; return 2
