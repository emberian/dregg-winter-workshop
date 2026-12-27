-- SPDX-License-Identifier: Apache-2.0
-- Adapted from docs/papers/zolean-self-upgrading-contracts/ExtractTheorems.lean (itself from Trjitt).
import Lean
import PanZk.Bushel.Meta
import PanZk.ZkLean.KernelConsistencyBook
import PanZk.ZkLean.HolographicEnv
import PanZk.ZkLean.ShardedReceiver
import PanZk.ZkLean.ProofCompiler
import PanZk.ZkLean.AgileVerifierConsistency
import PanZk.ZkLean.AgileVerifierChain
import PanZk.ZkLean.AgileVerifierPending
import PanZk.ZkLean.ReflectiveSkewRatchet
import PanZk.ZkLean.SkewRatchetBounty
import PanZk.ZkLean.AutonomousBountyLoop
import PanZk.ZkLean.SealedBounty
import PanZk.ZkLean.PendingMigration
import PanZk.ZkLean.WordRatchet

/-!
Theorem boxes for "Proof-Authenticated Optimizing DAOs". Run in `panzk/lean`:

    lake env lean ../../docs/papers/proof-authenticated-optimizing-daos/ExtractTheorems.lean

The file imports the compiled modules, checks the defining module and the axioms of each
theorem, and prints its signature with Lean's own printer. Standard output is the TeX include.
-/

open Lean Meta

namespace PraodPaper

/-- Box name, defining module, qualified declaration. -/
def targets : Array (String × Name × Name) := #[
  ("DeadRefines", `PanZk.Bushel.Meta, `PanZk.Bushel.dead_code_refines_every_floor),
  ("DeadLive", `PanZk.Bushel.Meta, `PanZk.Bushel.dead_code_not_live),
  ("NeverBricks", `PanZk.Bushel.Meta, `PanZk.Bushel.upgrade_never_bricks),
  ("ChainLength", `PanZk.Bushel.Meta, `PanZk.Bushel.ratchet_chain_length_le_initial_measure),
  ("Ransom", `PanZk.ZkLean.AgileVerifierChain, `PanZk.ZkLean.AgileVerifier.existential_exit_ransom_counterexample),
  ("Locked", `PanZk.ZkLean.ReflectiveSkewRatchet, `PanZk.ZkLean.ReflectiveSkewRatchet.ransom_refused),
  ("LockedNever", `PanZk.ZkLean.SkewRatchetBounty, `PanZk.ZkLean.SkewRatchetBounty.lockedPay_never_direct),
  ("OwnerRuns", `PanZk.ZkLean.SkewRatchetBounty, `PanZk.ZkLean.SkewRatchetBounty.owner_runs),
  ("Outputs", `PanZk.ZkLean.SkewRatchetBounty, `PanZk.ZkLean.SkewRatchetBounty.outputs_determined),
  ("RansomFree", `PanZk.ZkLean.SkewRatchetBounty, `PanZk.ZkLean.SkewRatchetBounty.ransom_free_exit),
  ("OwnerExit", `PanZk.ZkLean.SkewRatchetBounty, `PanZk.ZkLean.SkewRatchetBounty.owner_exit_after),
  ("Eliminates", `PanZk.ZkLean.AgileVerifierChain, `PanZk.ZkLean.AgileVerifier.paretoEquiv_eliminates_ransom),
  ("Eliminated", `PanZk.ZkLean.AgileVerifierPending, `PanZk.ZkLean.AgileVerifier.ransom_eliminated),
  ("LockPublic", `PanZk.ZkLean.AgileVerifierChain, `PanZk.ZkLean.AgileVerifier.pareto_lock_is_public),
  ("Copies", `PanZk.ZkLean.ReflectiveSkewRatchet, `PanZk.ZkLean.ReflectiveSkewRatchet.wallet_copies),
  ("Replay", `PanZk.ZkLean.ReflectiveSkewRatchet, `PanZk.ZkLean.ReflectiveSkewRatchet.replay_sound),
  ("Compact", `PanZk.ZkLean.ReflectiveSkewRatchet, `PanZk.ZkLean.ReflectiveSkewRatchet.realize_sat),
  ("Budget", `PanZk.ZkLean.ReflectiveSkewRatchet, `PanZk.ZkLean.ReflectiveSkewRatchet.book_budget),
  ("Upgrade", `PanZk.ZkLean.ReflectiveSkewRatchet, `PanZk.ZkLean.ReflectiveSkewRatchet.upgrade_sound),
  ("Principal", `PanZk.ZkLean.SkewRatchetBounty,
    `PanZk.ZkLean.SkewRatchetBounty.principal_conservation_under_any_ratchet_sequence),
  ("Prizes", `PanZk.ZkLean.SkewRatchetBounty, `PanZk.ZkLean.SkewRatchetBounty.prizes_bounded),
  ("Refund", `PanZk.ZkLean.SkewRatchetBounty, `PanZk.ZkLean.SkewRatchetBounty.refund_leaves_prizes),
  ("RefundFinders", `PanZk.ZkLean.SkewRatchetBounty, `PanZk.ZkLean.SkewRatchetBounty.refund_takes_nothing_from_finders),
  ("Finder", `PanZk.ZkLean.SkewRatchetBounty, `PanZk.ZkLean.SkewRatchetBounty.taken_is_leg_or_collision),
  ("FrontRun", `PanZk.ZkLean.SkewRatchetBounty, `PanZk.ZkLean.SkewRatchetBounty.certificate_names_one_finder),
  ("OpenOffer", `PanZk.ZkLean.SealedBounty, `PanZk.ZkLean.SealedBounty.Skew.open_offer_is_front_run),
  ("SealedOffer", `PanZk.ZkLean.SealedBounty, `PanZk.ZkLean.SealedBounty.Skew.sealed_offer_is_paid),
  ("Loop", `PanZk.ZkLean.AutonomousBountyLoop,
    `PanZk.ZkLean.AutonomousBountyLoop.self_optimizing_agent_ratchet_converges_and_preserves_floor),
  ("Settles", `PanZk.ZkLean.AutonomousBountyLoop, `PanZk.ZkLean.AutonomousBountyLoop.settles),
  ("LoopFrontRun", `PanZk.ZkLean.AutonomousBountyLoop, `PanZk.ZkLean.AutonomousBountyLoop.proof_names_one_finder),
  ("NoSecond", `PanZk.ZkLean.AutonomousBountyLoop, `PanZk.ZkLean.AutonomousBountyLoop.no_second_prize),
  ("Receiver", `PanZk.ZkLean.HolographicEnv, `PanZk.ZkLean.HolographicEnv.receiver_sound),
  ("ShardReceiver", `PanZk.ZkLean.ShardedReceiver, `PanZk.ZkLean.HolographicEnv.sharded_receiver_sound),
  ("ShardExample", `PanZk.ZkLean.ShardedReceiver, `PanZk.ZkLean.HolographicEnv.Shards.Control.nonvacuous),
  ("ShardRefusal", `PanZk.ZkLean.ShardedReceiver, `PanZk.ZkLean.HolographicEnv.Shards.Control.refusal),
  ("Cycle", `PanZk.ZkLean.ReflectiveSkewRatchet, `PanZk.ZkLean.ReflectiveSkewRatchet.cyclic_level_refused),
  ("Typed", `PanZk.ZkLean.KernelConsistencyBook, `PanZk.ZkLean.KernelConsistencyBook.AcceptedRun.typed),
  ("False", `PanZk.ZkLean.KernelConsistencyBook, `PanZk.ZkLean.KernelConsistencyBook.run_not_false),
  ("Pareto", `PanZk.ZkLean.AgileVerifierConsistency, `PanZk.ZkLean.AgileVerifierConsistency.agile_pareto_below_three),
  ("Compile", `PanZk.ZkLean.ProofCompiler, `PanZk.ZkLean.ProofCompiler.compileTyCertWith_cost_le),
  ("Wallet", `PanZk.ZkLean.ReflectiveSkewRatchet, `PanZk.ZkLean.ReflectiveSkewRatchet.wallet_defer),
  ("DeferAnyRoot", `PanZk.ZkLean.AgileVerifierPending, `PanZk.ZkLean.AgileVerifier.defer_any_root),
  ("WayOut", `PanZk.ZkLean.AgileVerifierPending, `PanZk.ZkLean.AgileVerifier.deferred_way_out),
  ("Pending", `PanZk.ZkLean.AgileVerifierPending, `PanZk.ZkLean.AgileVerifier.PendingMigration.one_move_sound),
  ("Sweep", `PanZk.ZkLean.ReflectiveSkewRatchet, `PanZk.ZkLean.ReflectiveSkewRatchet.sweep_exit),
  ("Lots", `PanZk.ZkLean.WordRatchet, `PanZk.ZkLean.WordRatchet.lots_same),
  ("WordBalance", `PanZk.ZkLean.PendingMigration, `PanZk.ZkLean.AgileVerifier.PendingMigration.balance_iff),
  ("Inbox", `PanZk.ZkLean.PendingMigration, `PanZk.ZkLean.AgileVerifier.PendingMigration.Asset.conserved),
  ("ShortInbox", `PanZk.ZkLean.PendingMigration, `PanZk.ZkLean.AgileVerifier.PendingMigration.sweep_refused),
  ("CheckedMove", `PanZk.ZkLean.PendingMigration, `PanZk.ZkLean.AgileVerifier.PendingMigration.checked_move),
  ("CheckedSweep", `PanZk.ZkLean.PendingMigration, `PanZk.ZkLean.ReflectiveSkewRatchet.checked_sweep_exit),
  ("Exit", `PanZk.ZkLean.AgileVerifierPending, `PanZk.ZkLean.AgileVerifier.PendingMigration.exit_available)
]

/-- Escape TeX. Identifiers can break after dots and underscores. -/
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
  | '∉' => "\\ensuremath{\\notin}" | '⊆' => "\\ensuremath{\\subseteq}" | '∪' => "\\ensuremath{\\cup}"
  | '∩' => "\\ensuremath{\\cap}" | '⊕' => "\\ensuremath{\\oplus}" | '▸' => "\\ensuremath{\\triangleright}"
  | '×' => "\\ensuremath{\\times}" | '∘' => "\\ensuremath{\\circ}" | '·' => "\\ensuremath{\\cdot}"
  | '⟨' => "\\ensuremath{\\langle}" | '⟩' => "\\ensuremath{\\rangle}" | '∣' => "\\ensuremath{\\mid}"
  | 'ℤ' => "\\ensuremath{\\mathbb{Z}}" | 'ℕ' => "\\ensuremath{\\mathbb{N}}" | '∅' => "\\ensuremath{\\emptyset}"
  | 'σ' => "\\ensuremath{\\sigma}" | 'α' => "\\ensuremath{\\alpha}" | 'β' => "\\ensuremath{\\beta}"
  | 'Γ' => "\\ensuremath{\\Gamma}" | 'ρ' => "\\ensuremath{\\rho}" | 'δ' => "\\ensuremath{\\delta}"
  | 'ε' => "\\ensuremath{\\varepsilon}" | 'τ' => "\\ensuremath{\\tau}" | 'μ' => "\\ensuremath{\\mu}"
  | 'π' => "\\ensuremath{\\pi}" | 'ν' => "\\ensuremath{\\nu}"
  | 'λ' => "\\ensuremath{\\lambda}" | 'ᶠ' => "\\ensuremath{{}^f}"
  | '₀' => "\\ensuremath{{}_0}" | '₁' => "\\ensuremath{{}_1}" | '₂' => "\\ensuremath{{}_2}"
  | '₃' => "\\ensuremath{{}_3}" | '₄' => "\\ensuremath{{}_4}" | '₅' => "\\ensuremath{{}_5}"
  | c => String.singleton c

def signature (env : Environment) (mod decl : Name) : IO (String × List Name) := do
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
    `PanZk.Zkvm.SemVmRefine, `PanZk.Zkvm.SemBookWP, `PanZk.Bushel, `Dsig,
    `PanZk.Zkvm.SolanaSquared, `PanZk.Zkvm.SolanaSquared.Sovereign,
    `Dsig.Compiler.FutamuraWordMembrane, `PanZk.Zkvm.BlindSequencing, `PanZk.Zkvm.SlotEncryption]
  let ctx : Core.Context := {
    fileName := "<paper>", fileMap := .ofString "", maxHeartbeats := 0
    options := Options.empty.setBool `pp.unicode.fun true |>.setBool `pp.proofs false
    openDecls := opens.map (.simple · [])
  }
  let render : CoreM (String × List Name) := do
    let allowed := [`propext, `Classical.choice, `Quot.sound]
    let axs := (← collectAxioms decl).toList
    for ax in axs do
      unless allowed.contains ax do throwError "{decl} depends on {ax}"
    let sig ← (PrettyPrinter.ppSignature decl).run' {} {}
    return ("theorem " ++ sig.fmt.pretty 62, allowed.filter axs.contains)
  match ← (render.run ctx { env }).toIO' with
  | .error e => throw <| IO.userError (← e.toMessageData.toString)
  | .ok ((s, axs), _) =>
    let t := String.join (s.toList.map texChar)
    for c in t.toList do
      if c.toNat > 127 then throw <| IO.userError s!"Unmapped symbol {c} (U+{c.toNat}) in {decl}"
    return (t, axs)

def modules : Array Name :=
  targets.foldl (fun mods (_, mod, _) => if mods.contains mod then mods else mods.push mod) #[]

/-- A failed box is reported in place and fails the run at the end, after every other box is printed. -/
def extract (env : Environment) : IO (String × Nat) := do
  let mut body := "% Generated from .olean files by docs/papers/proof-authenticated-optimizing-daos/ExtractTheorems.lean\n"
  let mut bad := 0
  for mod in modules do
    let src := mod.toString.replace "." "/" ++ ".lean"
    let blob ← IO.Process.run { cmd := "git", args := #["hash-object", "--no-filters", src] }
    body := body ++ s!"% source panzk/lean/{src} {blob.trimAscii}\n"
  for (label, mod, decl) in targets do
    match ← (signature env mod decl).toBaseIO with
    | .ok (t, axs) =>
      body := body ++ s!"% declaration {label} {mod} {decl}\n% axioms {label} {axs}\n" ++
        "\\newcommand{\\Lean" ++ label ++ "}{\\begin{leanbox}\n" ++ t ++ "\n\\end{leanbox}}\n"
    | .error e =>
      bad := bad + 1
      body := body ++ s!"% ERROR {label} {decl}: {e}\n"
  return (body ++ s!"% boxes {targets.size - bad} of {targets.size} from {modules.size} modules\n", bad)

end PraodPaper

run_cmd do
  let (body, bad) ← PraodPaper.extract (← Lean.getEnv)
  IO.print body
  if bad != 0 then throwError "{bad} theorem boxes failed"
