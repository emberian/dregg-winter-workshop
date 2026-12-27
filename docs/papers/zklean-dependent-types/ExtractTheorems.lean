-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Trjitt, docs/paper/ExtractTheorems.lean.
import Lean

/-! The paper's only theorem inventory. PaperImports loads every named module through the Lean frontend.
The verifier checks the complete output, including dependency blobs and the axiom
closure of each declaration. Run from this package directory. -/
open Lean Meta

def targets : Array (String × Name × Name) := #[
  ("CertSound", `PanZk.ZkLean.ConvCert, `PanZk.ZkLean.checkTy_sound),
  ("CertComplete", `PanZk.ZkLean.CertScaffolding, `PanZk.ZkLean.ProofCompiler.hasType_iff_exists_tyCert),
  ("CompileCost", `PanZk.ZkLean.ProofCompiler, `PanZk.ZkLean.ProofCompiler.compileTyCertWith_cost_le),
  ("Receiver", `PanZk.ZkLean.HolographicEnv, `PanZk.ZkLean.HolographicEnv.receiver_sound),
  ("Table", `PanZk.ZkLean.HolographicEnv, `PanZk.ZkLean.HolographicEnv.envTable_opens_iff),
  ("Core", `PanZk.ZkLean.ZkLeanEntryBoundary, `PanZk.ZkLean.EntryBoundary.entry_run_core),
  ("CoreRegion", `PanZk.ZkLean.ZkLeanEntryBoundary, `PanZk.ZkLean.EntryBoundary.coreBook_region),
  ("Trace", `PanZk.ZkLean.ZkLeanTraceReceiver, `PanZk.ZkLean.TraceReceiver.trace_receiver_sound),
  ("EqSound", `PanZk.ZkLean.KernelSound, `PanZk.ZkLean.KernelModel.eqIn_sound),
  ("DenUnique", `PanZk.ZkLean.KernelModel, `PanZk.ZkLean.KernelModel.den_unique),
  ("TyUnique", `PanZk.ZkLean.KernelModel, `PanZk.ZkLean.KernelModel.ty_unique),
  ("Below", `PanZk.ZkLean.KernelConsistency, `PanZk.ZkLean.KernelConsistency.consistent_below_three),
  ("Levels", `PanZk.ZkLean.KernelConsistency, `PanZk.ZkLean.KernelConsistency.consistent_iff_levels),
  ("Tower", `PanZk.ZkLean.KernelConsistency, `PanZk.ZkLean.KernelConsistency.consistent_of_tower),
  ("RunFalse", `PanZk.ZkLean.KernelConsistencyBook, `PanZk.ZkLean.KernelConsistencyBook.run_not_false),
  ("Built", `PanZk.ZkLean.KernelGrammar, `PanZk.ZkLean.KernelGrammar.built_model),
  ("BuiltConsistent", `PanZk.ZkLean.KernelGrammar, `PanZk.ZkLean.KernelGrammar.built_consistent),
  ("Refutes", `PanZk.ZkLean.KernelGrammar, `PanZk.ZkLean.KernelGrammar.receiver_refutes),
  ("TraceRefutes", `PanZk.ZkLean.ZkLeanTraceReceiver, `PanZk.ZkLean.TraceReceiver.trace_receiver_refutes),
  ("Example", `PanZk.ZkLean.KernelGrammar, `PanZk.ZkLean.KernelGrammar.example_built),
  ("ExampleChecked", `PanZk.ZkLean.KernelGrammar, `PanZk.ZkLean.KernelGrammar.example_checked),
  ("Enumeration", `PanZk.ZkLean.KernelFamilies, `PanZk.ZkLean.KernelGrammar.Family.enumeration),
  ("Product", `PanZk.ZkLean.KernelFamilies, `PanZk.ZkLean.KernelGrammar.Family.product),
  ("PlainSound", `PanZk.ZkLean.KernelGrammar, `PanZk.ZkLean.KernelGrammar.checkPlain_sound),
  ("FamiliesChecked", `PanZk.ZkLean.KernelGrammar, `PanZk.ZkLean.KernelGrammar.families_checked),
  ("FamiliesConsistent", `PanZk.ZkLean.KernelGrammar, `PanZk.ZkLean.KernelGrammar.families_consistent),
  ("RawTotal", `PanZk.ZkLean.KernelConsistency, `PanZk.ZkLean.KernelConsistency.raw_total),
  ("RawAll", `PanZk.ZkLean.KernelConsistency, `PanZk.ZkLean.KernelConsistency.untyped_conversion_types_all),
  ("RawNot", `PanZk.ZkLean.KernelConsistency, `PanZk.ZkLean.KernelConsistency.untyped_conversion_not_derivable),
  ("EventAnswers", `PanZk.ZkLean.ZkLeanErrorBound, `PanZk.ZkLean.ErrorBound.no_hashEvent),
  ("TagSeparation", `PanZk.ZkLean.ZkLeanEnv, `PanZk.ZkLean.SemVmBookSound.instBody_separate),
  ("AnswerCount", `PanZk.ZkLean.ZkLeanErrorBound, `PanZk.ZkLean.ErrorBound.badAnswers_le),
  ("Attempt", `PanZk.ZkLean.ZkLeanErrorBound, `PanZk.ZkLean.ErrorBound.attempt_passes_le),
  ("Total", `PanZk.ZkLean.ZkLeanErrorBound, `PanZk.ZkLean.ErrorBound.total_error_le)
]

def allowed : List Name := [`propext, `Classical.choice, `Quot.sound]

/-- One character of a statement in a typewriter font. -/
def texChar : Char → String
  | '\\' => "\\textbackslash{}" | '{' => "\\{" | '}' => "\\}" | '_' => "\\_" | '%' => "\\%" | '&' => "\\&" | '#' => "\\#" | '$' => "\\$"
  | '^' => "\\textasciicircum{}" | '~' => "\\textasciitilde{}" | '\'' => "\\textquotesingle{}" | '-' => "{-}" | '`' => "\\textasciigrave{}"
  | '<' => "\\ensuremath{<}" | '>' => "\\ensuremath{>}"
  | '∀' => "\\ensuremath{\\forall}" | '∃' => "\\ensuremath{\\exists}" | '→' => "\\ensuremath{\\to}" | '↦' => "\\ensuremath{\\mapsto}"
  | '↔' => "\\ensuremath{\\leftrightarrow}" | '∧' => "\\ensuremath{\\land}" | '∨' => "\\ensuremath{\\lor}" | '¬' => "\\ensuremath{\\neg}"
  | '≠' => "\\ensuremath{\\neq}" | '≤' => "\\ensuremath{\\le}" | '≥' => "\\ensuremath{\\ge}" | '∈' => "\\ensuremath{\\in}" | '×' => "\\ensuremath{\\times}"
  | '∘' => "\\ensuremath{\\circ}" | '⟨' => "\\ensuremath{\\langle}" | '⟩' => "\\ensuremath{\\rangle}" | '·' => "\\ensuremath{\\cdot}" | '∣' => "\\ensuremath{\\mid}"
  | '⊕' => "\\ensuremath{\\oplus}" | '⊆' => "\\ensuremath{\\subseteq}" | '∩' => "\\ensuremath{\\cap}" | '∪' => "\\ensuremath{\\cup}" | 'ℤ' => "\\ensuremath{\\mathbb{Z}}"
  | 'α' => "\\ensuremath{\\alpha}" | 'β' => "\\ensuremath{\\beta}" | 'γ' => "\\ensuremath{\\gamma}" | 'δ' => "\\ensuremath{\\delta}" | 'Δ' => "\\ensuremath{\\Delta}" | 'τ' => "\\ensuremath{\\tau}"
  | 'ρ' => "\\ensuremath{\\rho}" | 'σ' => "\\ensuremath{\\sigma}" | 'Φ' => "\\ensuremath{\\Phi}" | 'ℕ' => "\\ensuremath{\\mathbb{N}}"
  | '₀' => "\\ensuremath{{}_0}" | '₁' => "\\ensuremath{{}_1}" | '₂' => "\\ensuremath{{}_2}" | '₃' => "\\ensuremath{{}_3}" | '₄' => "\\ensuremath{{}_4}" | '✝' => "\\ensuremath{\\dagger}"
  | '↑' => "\\ensuremath{\\uparrow}" | '∉' => "\\ensuremath{\\notin}" | '∅' => "\\ensuremath{\\emptyset}" | 'ₓ' => "\\ensuremath{{}_x}"
  | '⋯' => "\\ensuremath{\\cdots}" | 'ℓ' => "\\ensuremath{\\ell}" | 'κ' => "\\ensuremath{\\kappa}"
  | 'ν' => "\\ensuremath{\\nu}" | '.' => ".\\allowbreak{}"
  | ' ' => "\\ " | '\n' => "\\\\\n"
  | 'Ω' => "\\ensuremath{\\Omega}" | 'Γ' => "\\ensuremath{\\Gamma}" | 'ₗ' => "\\ensuremath{{}_l}"
  | c => String.singleton c

def tex (s : String) : String := String.join (s.toList.map texChar)

/-- Characters in a line of one column of the paper. Longer names break at the next space. -/
def columns : Nat := 55

/-- The statement of `decl`, and the axioms behind it. -/
def statement (env : Environment) (decl : Name) (opens : List Name) : IO (String × Array Name) := do
  let opts := Options.empty.setBool `pp.unicode.fun true |>.setBool `pp.proofs false
  let ctx : Core.Context := { fileName := "<extract>", fileMap := .ofString "", options := opts, openDecls := opens.map (.simple · []), maxHeartbeats := 0 }
  let act : CoreM (String × Array Name) := do
    let sig ← (PrettyPrinter.ppSignature decl).run' {} {}
    return (sig.fmt.pretty columns, ← collectAxioms decl)
  match ← (act.run ctx { env }).toIO' with
  | .ok (r, _) => return r
  | .error e => throw <| IO.userError s!"{decl}: {← e.toMessageData.toString}"

/-- Lean's own modules are pinned by lean-toolchain. Resolve all other imports
including the external Lake repositories. A new module root requires a mapping. -/
def source? (mod : Name) : IO (Option String) := do
  let packages := "panzk/lean/.lake/packages/"
  let dir ← match mod.getRoot with
    | `Init | `Lean | `Std | `Lake | `ExtractTheorems => return none
    | `Dsig => pure "dsig-v2/lean/"
    | `PanZk | `Solana => pure "panzk/lean/"
    | `SolanaLift => pure "solana-lift/lean/"
    | `RvLift => pure "rvlift/lean/"
    | `Trjitt | `Arm | `ZellicX86 | `Specs | `Tactics => pure (packages ++ "trjitt/")
    | `Svm => pure (packages ++ "svm/")
    | `PqTlsn => pure (packages ++ "pqtlsn/lean/")
    | _ => throw <| IO.userError s!"unmapped module {mod}"
  return some (dir ++ mod.toString.replace "." "/" ++ ".lean")

/-- Called by the frontend after it has loaded all extensions and declarations. -/
def printPaperTheorems (env : Environment) : IO Unit := do
  let paths := (← env.header.moduleNames.filterMapM source?).qsort (· < ·)
  let hashes ← IO.Process.run {cmd := "git", args :=
    #["-C", "../../..", "hash-object", "--no-filters", "--"] ++ paths}
  let blobs := hashes.trimAscii.toString.splitOn "\n"
  unless paths.size == blobs.length do throw <| IO.userError "missing module hashes"
  let mut body := "% ExtractTheorems.lean — compiled signatures\n"
  for file in paths, blob in blobs do
    body := body ++ s!"% source {file} {blob}\n"
  for (label, mod, decl) in targets do
    let some (.thmInfo _) := env.find? decl | throw <| IO.userError s!"not a theorem: {decl}"
    let some i := env.getModuleIdxFor? decl | throw <| IO.userError s!"no module: {decl}"
    unless env.header.moduleNames[i.toNat]! == mod do
      throw <| IO.userError s!"{decl} does not belong to {mod}"
    let (sig, axs) ← statement env decl [decl.getPrefix, mod, `PanZk.ZkLean, `PanZk.ZkLean.SemVmBook, `PanZk.ZkLean.SemVmBookSound, `PanZk.ZkLean.KernelModel,
      `PanZk.ZkLean.KernelConsistency, `PanZk.ZkLean.Teeth, `PanZk.ZkLean.HolographicEnv, `PanZk.Zkvm.SemVmRefine, `PanZk.Zkvm.SemBookWP, `PanZk.Zkvm.SemVmLinks, `PanZk.Zkvm.SemVmRegionsEmit, `Dsig.Piop,
      `Dsig.Piop.Twist, `Dsig.ConcreteSecurity]
    for ax in axs do
      unless allowed.contains ax do throw <| IO.userError s!"{decl} depends on {ax}"
    let used := String.intercalate "," ((axs.map toString).qsort (· < ·)).toList
    -- A single appendix call can render several individually audited boxes.
    let more := match label with
      | "ExampleChecked" => "\\LeanEnumeration\\LeanProduct\\LeanPlainSound\\LeanFamiliesChecked\\LeanFamiliesConsistent"
      | "EventAnswers" => "\\LeanTagSeparation"
      | _ => ""
    body := body ++ s!"% theorem {label} {mod} {decl} [{used}]\n"
    body := body ++ s!"\\newcommand\{\\Lean{label}}\{\\begin\{leanbox}\n{tex ("theorem " ++ sig)}\n\\end\{leanbox}{more}}\n"
  IO.print (body ++ "% end of compiled signatures\n")

/-- Run the registered quotation module in the ordinary Lean frontend. Re-elaborate
its command even if Lake has cached the module. No proof library needs native code. -/
def main : IO Unit := do
  let r ← IO.Process.output { cmd := "lean", args := #["PaperImports.lean"] }
  unless r.exitCode == 0 do throw <| IO.userError (r.stdout ++ r.stderr)
  IO.print r.stdout
