-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Trjitt, docs/paper/ExtractTheorems.lean.
import Lean

/-! The paper's only theorem inventory. PaperImports loads every named module through the Lean frontend.
The verifier checks the complete output, including dependency blobs and the axiom
closure of each declaration. Run from this package directory. -/
open Lean Meta

def targets : Array (String × Name × Name) := #[
  ("Trap", `Dsig.Compiler.SkewPass, `Dsig.Compiler.SkewPass.trap_refuted),
  ("Projection", `Dsig.Piop.MosaicGbf2Acc, `Dsig.Piop.MosaicGbf2Acc.mosaicSubcube_projection_eq),
  ("Overlap", `Dsig.Piop.MosaicGbf2Acc, `Dsig.Piop.MosaicGbf2Acc.mosaic_overlapping_subcubes_alias_tooth),
  ("Virtual", `Dsig.Compiler.VirtualMosaic, `Dsig.Compiler.VirtualMosaic.virtual_subcube_claim_split_exact),
  ("Selector", `Dsig.Piop.BinaryRouter, `Dsig.Piop.Router.tooth_two_amounts_route_to_neither),
  ("Trace", `Dsig.Crypto.CosetZkBaseFold, `Dsig.Crypto.CosetZkBaseFold.gf64_trace_mask_uniform_on_kerTr),
  ("Coupling", `Dsig.Crypto.PadCouplingZk, `Dsig.Crypto.PadCouplingZk.padCoupling_sampleDist_tv_zero),
  ("Unshifted", `Dsig.Crypto.PadCouplingZk, `Dsig.Crypto.PadCouplingZk.tooth_unshifted_subspace_highNovelPad_leaks_word0),
  ("Fold", `Dsig.Piop.MosaicGbf2Acc, `Dsig.Piop.MosaicGbf2Acc.batchFoldOps_zero_deciderCost),
  ("Flush", `Dsig.Piop.MosaicGbf2Acc, `Dsig.Piop.MosaicGbf2Acc.decideRoot_flushes_claims_root),
  ("Defect", `Dsig.Piop.MosaicGbf2Acc, `Dsig.Piop.MosaicGbf2Acc.gbf2ClaimBatch_badChallenges_le),
  ("Specialize", `PanZk.Zkvm.UniversalHolographicVk, `PanZk.Zkvm.UniversalHolographicVk.check_cost),
  ("Guest", `PanZk.Zkvm.UniversalHolographicVk, `PanZk.Zkvm.UniversalHolographicVk.stitchSkew_exact),
  ("Stitch", `Dsig.Compiler.SkewMosaic, `Dsig.Compiler.SkewMosaic.stitchSkew),
  ("Monotone", `Dsig.Compiler.SkewMosaic, `Dsig.Compiler.SkewMosaic.Run.monotone),
  ("Extend", `Dsig.Compiler.SkewMosaic, `Dsig.Compiler.SkewMosaic.Run.extend),
  ("Path", `RvLift.Cfg.Sound, `RvLift.Cfg.cfgKey_path_independent),
  ("Frames", `RvLift.Cfg.Sound, `RvLift.Cfg.cfgCircuit_halts_sound),
  ("Straddle", `RvLift.Cfg.ByteMem, `RvLift.Cfg.tooth_unaligned_single_cell_truncates_straddle),
  ("Pocket", `SolanaLift.Cfg.PocketMem, `SolanaLift.Cfg.Pocket.no_alias),
  ("Meter", `SolanaLift.Cfg.Meter, `SolanaLift.Cfg.potential_tree),
  ("Budget", `Dsig.ConcreteSecurity.DagPcdQromUnionBound, `Dsig.ConcreteSecurity.DagPcdQromUnionBound.dag_pcd_1m_nodes_qrom148_error_sum_le),
  ("Tight", `Dsig.ConcreteSecurity.DagPcdQromUnionBound, `Dsig.ConcreteSecurity.DagPcdQromUnionBound.qrom148_row20_meets_and_tight),
  ("Miss", `Dsig.ConcreteSecurity.DagPcdQromUnionBound, `Dsig.ConcreteSecurity.DagPcdQromUnionBound.tooth_rbr_284_misses_qrom148),
  ("Stride", `Dsig.Cost.Circuit, `Dsig.Cost.Circuit.le_stride)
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
  let packages := "solana-lift/lean/.lake/packages/"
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
    let (sig, axs) ← statement env decl [decl.getPrefix, mod, `Dsig.Piop, `Dsig.BinField, `Dsig.Spine]
    for ax in axs do
      unless allowed.contains ax do throw <| IO.userError s!"{decl} depends on {ax}"
    let used := String.intercalate "," ((axs.map toString).qsort (· < ·)).toList
    body := body ++ s!"% theorem {label} {mod} {decl} [{used}]\n"
    body := body ++ s!"\\newcommand\{\\Lean{label}}\{\\begin\{leanbox}\\typeout\{MosaicBox-{label}}\n{tex ("theorem " ++ sig)}\n\\end\{leanbox}}\n"
  IO.print (body ++ "% end of compiled signatures\n")

/-- Run the registered quotation module in the ordinary Lean frontend. Re-elaborate
its command even if Lake has cached the module. Lake supplies the module map
because RvMachine and PaperRv provide different parts of the RvLift namespace.
A plain Lean invocation only searches the first RvLift directory it finds. -/
def main : IO Unit := do
  let r ← IO.Process.output {
    cmd := "lake", args := #["--log-level=error", "lean", "PaperImports.lean"] }
  unless r.exitCode == 0 do throw <| IO.userError (r.stdout ++ r.stderr)
  IO.print r.stdout
