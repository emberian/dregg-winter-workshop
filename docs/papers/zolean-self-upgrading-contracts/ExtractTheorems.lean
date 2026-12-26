-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Trjitt, docs/paper/ExtractTheorems.lean.
import Lean

/-!
Run `lake exe zolean-paper-theorems` in `docs` after building the modules listed by
`lake exe zolean-paper-theorems --modules`. The paper checker can do both steps.
The printer reads theorem types from the compiled environment. The source IDs in the
output identify the corresponding files for readers comparing different revisions.
-/

open Lean Meta

namespace ZoleanPaper

/-- Box name, defining module, qualified declaration. -/
def targets : Array (String × Name × Name) := #[
  ("DeadRefines", `PanZk.Bushel.Meta, `PanZk.Bushel.dead_code_refines_every_floor),
  ("DeadLive", `PanZk.Bushel.Meta, `PanZk.Bushel.dead_code_not_live),
  ("Typed", `PanZk.ZkLean.KernelConsistencyBook, `PanZk.ZkLean.KernelConsistencyBook.AcceptedRun.typed),
  ("False", `PanZk.ZkLean.KernelConsistencyBook, `PanZk.ZkLean.KernelConsistencyBook.run_not_false),
  ("Receiver", `PanZk.ZkLean.HolographicEnv, `PanZk.ZkLean.HolographicEnv.receiver_sound),
  ("Compile", `PanZk.ZkLean.ProofCompiler, `PanZk.ZkLean.ProofCompiler.compileTyCertWith_cost_le),
  ("Pareto", `PanZk.ZkLean.AgileVerifierConsistency, `PanZk.ZkLean.AgileVerifierConsistency.agile_pareto_below_three),
  ("Ransom", `PanZk.ZkLean.AgileVerifierChain, `PanZk.ZkLean.AgileVerifier.existential_exit_ransom_counterexample),
  ("Cycle", `PanZk.ZkLean.ReflectiveSkewRatchet, `PanZk.ZkLean.ReflectiveSkewRatchet.cyclic_level_refused),
  ("Upgrade", `PanZk.ZkLean.ReflectiveSkewRatchet, `PanZk.ZkLean.ReflectiveSkewRatchet.upgrade_sound),
  ("Replay", `PanZk.ZkLean.ReflectiveSkewRatchet, `PanZk.ZkLean.ReflectiveSkewRatchet.replay_sound),
  ("Compact", `PanZk.ZkLean.ReflectiveSkewRatchet, `PanZk.ZkLean.ReflectiveSkewRatchet.realize_sat),
  ("Budget", `PanZk.ZkLean.ReflectiveSkewRatchet, `PanZk.ZkLean.ReflectiveSkewRatchet.book_budget),
  ("Wallet", `PanZk.ZkLean.ReflectiveSkewRatchet, `PanZk.ZkLean.ReflectiveSkewRatchet.wallet_defer),
  ("Copies", `PanZk.ZkLean.ReflectiveSkewRatchet, `PanZk.ZkLean.ReflectiveSkewRatchet.wallet_copies),
  ("Locked", `PanZk.ZkLean.ReflectiveSkewRatchet, `PanZk.ZkLean.ReflectiveSkewRatchet.ransom_refused),
  ("Pending", `PanZk.ZkLean.AgileVerifierPending, `PanZk.ZkLean.AgileVerifier.PendingMigration.one_move_sound),
  ("Sweep", `PanZk.ZkLean.ReflectiveSkewRatchet, `PanZk.ZkLean.ReflectiveSkewRatchet.sweep_exit),
  ("Exit", `PanZk.ZkLean.AgileVerifierPending, `PanZk.ZkLean.AgileVerifier.PendingMigration.exit_available)
]

/-- Escape TeX before inserting signatures into macro bodies. Identifiers can
break after dots and underscores regardless of the printer's line breaks. -/
def texChar : Char → String
  | '\\' => "\\textbackslash{}" | '{' => "\\{" | '}' => "\\}" | '%' => "\\%" | '&' => "\\&"
  | '#' => "\\#" | '$' => "\\$" | '_' => "\\_\\allowbreak{}" | '.' => ".\\allowbreak{}"
  | '~' => "\\textasciitilde{}" | '^' => "\\textasciicircum{}" | '\'' => "\\textquotesingle{}"
  | ' ' => "\\ " | '\n' => "\\\\\n" | '-' => "{-}" | '`' => "\\textasciigrave{}"
  | '<' => "\\ensuremath{<}" | '>' => "\\ensuremath{>}" | '↑' => "\\ensuremath{\\uparrow}"
  | '∀' => "\\ensuremath{\\forall}" | '∃' => "\\ensuremath{\\exists}" | '→' => "\\ensuremath{\\to}"
  | '↦' => "\\ensuremath{\\mapsto}" | '↔' => "\\ensuremath{\\leftrightarrow}" | '¬' => "\\ensuremath{\\neg}"
  | '∧' => "\\ensuremath{\\land}" | '∨' => "\\ensuremath{\\lor}" | '≠' => "\\ensuremath{\\ne}"
  | '≤' => "\\ensuremath{\\le}" | '≥' => "\\ensuremath{\\ge}" | '∈' => "\\ensuremath{\\in}"
  | '×' => "\\ensuremath{\\times}" | '∘' => "\\ensuremath{\\circ}" | '·' => "\\ensuremath{\\cdot}"
  | '⟨' => "\\ensuremath{\\langle}" | '⟩' => "\\ensuremath{\\rangle}" | '∣' => "\\ensuremath{\\mid}"
  | 'ℤ' => "\\ensuremath{\\mathbb{Z}}" | 'ℕ' => "\\ensuremath{\\mathbb{N}}" | '∅' => "\\ensuremath{\\emptyset}"
  | 'σ' => "\\ensuremath{\\sigma}" | 'α' => "\\ensuremath{\\alpha}" | 'β' => "\\ensuremath{\\beta}"
  | 'Γ' => "\\ensuremath{\\Gamma}" | 'ρ' => "\\ensuremath{\\rho}" | 'δ' => "\\ensuremath{\\delta}"
  | '₀' => "\\ensuremath{{}_0}" | '₁' => "\\ensuremath{{}_1}" | '₂' => "\\ensuremath{{}_2}"
  | '₃' => "\\ensuremath{{}_3}" | '₄' => "\\ensuremath{{}_4}" | '₅' => "\\ensuremath{{}_5}"
  | c => String.singleton c

/-- Pretty printing follows the Trjitt paper's `ExtractTheorems`. -/
def signature (env : Environment) (mod decl : Name) : IO String := do
  let some (.thmInfo _) := env.find? decl | throw <| IO.userError s!"Missing theorem {decl}"
  unless env.getModuleIdxFor? decl == env.getModuleIdx? mod do
    throw <| IO.userError s!"{decl} is defined outside {mod}"
  let opens := [mod, `PanZk.ZkLean, `PanZk.ZkLean.SemVmBook, `PanZk.ZkLean.SemVmBookSound,
    `PanZk.ZkLean.AgileVerifier, `PanZk.ZkLean.AgileVerifier.PendingMigration,
    `PanZk.ZkLean.KernelModel, `PanZk.ZkLean.KernelConsistency, `PanZk.ZkLean.Teeth,
    `Dsig.Compiler, `Dsig.Compiler.SlabCall, `Dsig.Compiler.SlabCircuit, `Dsig.Compiler.WRegion,
    `Dsig.Compiler.SlabSupercompile, `Dsig.Compiler.WordRvsdg, `PanZk.ZkLean.ReflectiveTacticBooks,
    `PanZk.ZkLean.SkewRatchetBounty, `PanZk.ZkLean.ParetoRatchetFloor, `PanZk.ZkLean.VaultFloor,
    `PanZk.ZkLean.VkRefinement, `PanZk.ZkLean.AgileVerifierEnv, `PanZk.ZkLean.AgileVerifierShards,
    `PanZk.Zkvm.SemVmRefine, `PanZk.Zkvm.SemBookWP, `PanZk.Bushel, `Dsig]
  let ctx : Core.Context := {
    fileName := "<paper>", fileMap := .ofString "", maxHeartbeats := 0
    options := Options.empty.setBool `pp.unicode.fun true |>.setBool `pp.proofs false
    openDecls := opens.map (.simple · [])
  }
  let render : CoreM String := do
    let allowed := [`propext, `Classical.choice, `Quot.sound]
    for ax in ← collectAxioms decl do
      unless allowed.contains ax do throwError "{decl} depends on {ax}"
    let sig ← (PrettyPrinter.ppSignature decl).run' {} {}
    return ("theorem " ++ sig.fmt.pretty 48)
  match ← (render.run ctx { env }).toIO' with
  | .error e => throw <| IO.userError (← e.toMessageData.toString)
  | .ok (s, _) =>
    let t := String.join (s.toList.map texChar)
    for c in t.toList do
      if c.toNat > 127 then throw <| IO.userError s!"Unmapped symbol {c} in {decl}"
    return t

def modules : Array Name :=
  targets.foldl (fun mods (_, mod, _) => if mods.contains mod then mods else mods.push mod) #[]

/-- The frontend has already imported the modules and initialized their extensions. -/
def extract (env : Environment) : IO String := do
  let mut body := "% Generated from .olean files by ExtractTheorems.lean\n"
  for mod in modules do
    let src := "panzk/lean/" ++ mod.toString.replace "." "/" ++ ".lean"
    let blob ← IO.Process.run { cmd := "git", args := #["hash-object", "--no-filters", "../" ++ src] }
    body := body ++ s!"% source {src} {blob.trimAscii}\n"
  for (label, mod, decl) in targets do
    let t ← signature env mod decl
    body := body ++ s!"% declaration {label} {mod} {decl}\n" ++
      "\\newcommand{\\Lean" ++ label ++ "}{\\begin{leanbox}\n" ++ t ++ "\n\\end{leanbox}}\n"
  return body

end ZoleanPaper

def main (args : List String) : IO Unit := do
  let mods := ZoleanPaper.modules
  if args == ["--modules"] then
    for mod in mods do IO.println mod
    return
  let checking := args.head? == some "--check"
  let out := (if checking then args.drop 1 else args).headD ".lake/build/zolean-theorems.tex"
  -- Use the same import list as --modules. The ordinary Lean frontend owns
  -- extension initialization, including the pretty printer's environment.
  let imports := String.join (mods.toList.map fun m => s!"import {m}\n")
  let input := "import ExtractTheorems\n" ++ imports ++
    "run_cmd do IO.print (← ZoleanPaper.extract (← Lean.getEnv))\n"
  let r ← IO.Process.output { cmd := "lean", args := #["--stdin"] } (some input)
  unless r.exitCode == 0 do throw <| IO.userError (r.stdout ++ r.stderr)
  let body := r.stdout
  unless body.startsWith "% Generated from .olean files by ExtractTheorems.lean\n" &&
      body.endsWith "\\end{leanbox}}\n" do
    throw <| IO.userError s!"Unexpected theorem printer output: {body}"
  if checking then
    unless (← IO.FS.readFile out) == body do throw <| IO.userError s!"Stale theorem boxes in {out}"
  else
    IO.FS.writeFile out body
  IO.println s!"{ZoleanPaper.targets.size} theorem boxes from {mods.size} modules"
