-- SPDX-License-Identifier: Apache-2.0
-- Adapted from docs/papers/proof-authenticated-optimizing-daos/ExtractTheorems.lean (itself from Trjitt).
import Lean
import PanZk.Zkvm.ObliviousDirectoryAccount
import PanZk.Zkvm.ObliviousDirectoryLookup
import PanZk.Zkvm.DirectoryWitnesses
import PanZk.Zkvm.DirectoryTree
import PanZk.Bushel.SilentPreOnboarding
import PanZk.Bushel.AnonymousGuardianRecovery
import PanZk.Bushel.AnonymousGuardianTurns
import Dsig.Crypto.PqMultiKeyFmd
import Dreggference.ObliviousNaming
import Dreggference.ObliviousNamingLookup
import Dreggference.ObliviousNamingCircuits
import Dreggference.ToprfRequestCircuit
import Dreggference.ObliviousNamingAccount
import Dreggference.ObliviousNamingGraduation

/-!
Theorem boxes for "Names Nobody Can List". Run in `dreggference/lean`:

    lake env lean ../../docs/papers/names-nobody-can-list/ExtractTheorems.lean

The file imports the compiled modules, checks the defining module and the axioms of each
theorem, and prints its signature with Lean's own printer. Standard output has two parts: the
signatures as plain text (for reading), then the TeX include.
-/

open Lean Meta

namespace NamingPaper

/-- Box name, defining module, qualified declaration. -/
def targets : Array (String × Name × Name) := #[
  ("AccountPath", `Dreggference.ObliviousNamingAccount, `Dreggference.ObliviousNaming.Account.certified_lookup),
  ("EmptyPath", `Dreggference.ObliviousNamingAccount, `Dreggference.ObliviousNaming.Account.certified_genesis),
  ("Evaluation", `Dreggference.ObliviousNamingGraduation, `Dreggference.ObliviousNaming.Graduation.Evaluation.correct),
  ("ApprovalSweep", `Dreggference.ObliviousNamingGraduation, `Dreggference.ObliviousNaming.Graduation.approval_sweeps),
  ("CommitteeFixture", `Dreggference.ObliviousNamingGraduation, `Dreggference.ObliviousNaming.Graduation.centre_runs),
  ("LinkedHashes", `Dreggference.ObliviousNamingGraduation, `Dreggference.ObliviousNaming.Graduation.Linked.hashes),
  ("CommitteeClaim", `Dreggference.ObliviousNamingGraduation, `Dreggference.ObliviousNaming.Graduation.first_claim),
  ("ApprovalFixture", `Dreggference.ObliviousNamingGraduation, `Dreggference.ObliviousNaming.Graduation.approval_fixture),
  ("Partition", `PanZk.Zkvm.ObliviousDirectoryAccount, `PanZk.Zkvm.ObliviousDirectoryAccount.DirInv.partitionsDomain),
  ("Genesis", `PanZk.Zkvm.ObliviousDirectoryAccount, `PanZk.Zkvm.ObliviousDirectoryAccount.directoryGenesis_inv),
  ("Invariant", `PanZk.Zkvm.ObliviousDirectoryAccount, `PanZk.Zkvm.ObliviousDirectoryAccount.directoryStep_preserves_inv),
  ("Lookup", `Dreggference.ObliviousNamingLookup, `Dreggference.ObliviousNaming.reachable_name_lookup),
  ("Complete", `Dreggference.ObliviousNamingLookup, `Dreggference.ObliviousNaming.name_lookup_complete),
  ("State", `PanZk.Zkvm.ObliviousDirectoryAccount, `PanZk.Zkvm.ObliviousDirectoryAccount.dirStatePreimage_length),
  ("StateInj", `PanZk.Zkvm.ObliviousDirectoryAccount, `PanZk.Zkvm.ObliviousDirectoryAccount.dirStatePreimage_inj),
  ("NoSplit", `PanZk.Zkvm.ObliviousDirectoryAccount, `PanZk.Zkvm.ObliviousDirectoryAccount.lastProof_universal_kt_auditor_no_split_view),
  ("Step", `PanZk.Zkvm.ObliviousDirectoryAccount, `PanZk.Zkvm.ObliviousDirectoryAccount.settled_step_unique),
  ("Certificate", `PanZk.Zkvm.ObliviousDirectoryAccount, `PanZk.Zkvm.ObliviousDirectoryAccount.register_requires_certificate),
  ("Owner", `PanZk.Zkvm.ObliviousDirectoryAccount, `PanZk.Zkvm.ObliviousDirectoryAccount.update_requires_owner),
  ("Authority", `PanZk.Zkvm.ObliviousDirectoryAccount, `PanZk.Zkvm.ObliviousDirectoryAccount.unauthorized_updateOrRotate_refused),
  ("Seal", `PanZk.Zkvm.ObliviousDirectoryAccount, `PanZk.Zkvm.ObliviousDirectoryAccount.sealBatch_refused_while_due),
  ("Clock", `PanZk.Zkvm.ObliviousDirectoryAccount, `PanZk.Zkvm.ObliviousDirectoryAccount.advanceClockWheel_refused_while_due),
  ("Payload", `PanZk.Zkvm.ObliviousDirectoryAccount, `PanZk.Zkvm.ObliviousDirectoryAccount.wrong_forced_payload_refused),
  ("Due", `PanZk.Zkvm.ObliviousDirectoryAccount, `PanZk.Zkvm.ObliviousDirectoryAccount.forced_registration_uncensorable_within_window),
  ("Trace", `PanZk.Zkvm.ObliviousDirectoryAccount, `PanZk.Zkvm.ObliviousDirectoryAccount.forced_registration_trace_witness),
  ("Relation", `PanZk.Zkvm.ObliviousDirectoryLookup, `PanZk.Zkvm.ObliviousDirectoryLookup.Request.checked_sound),
  ("Admitted", `PanZk.Zkvm.ObliviousDirectoryLookup, `PanZk.Zkvm.ObliviousDirectoryLookup.Request.admitted_request_sound),
  ("Clear", `PanZk.Zkvm.ObliviousDirectoryLookup, `PanZk.Zkvm.ObliviousDirectoryLookup.Request.clear_rounds_exactly),
  ("Quorums", `PanZk.Zkvm.ObliviousDirectoryLookup, `PanZk.Zkvm.ObliviousDirectoryLookup.Request.two_accepted_roundings),
  ("Noise", `PanZk.Zkvm.ObliviousDirectoryLookup, `PanZk.Zkvm.ObliviousDirectoryLookup.Request.noise_bound),
  ("Rounding", `PanZk.Zkvm.ObliviousDirectoryLookup, `PanZk.Zkvm.ObliviousDirectoryLookup.Request.honest_rounding),
  ("Radius", `PanZk.Zkvm.ObliviousDirectoryLookup, `PanZk.Zkvm.ObliviousDirectoryLookup.Request.concrete_radius),
  ("Unblind", `PanZk.Zkvm.ObliviousDirectoryLookup, `PanZk.Zkvm.ObliviousDirectoryLookup.Request.unblind_identity),
  ("LookupCorrect", `PanZk.Zkvm.ObliviousDirectoryLookup, `PanZk.Zkvm.ObliviousDirectoryLookup.Request.lookup_correct),
  ("LookupPremises", `PanZk.Zkvm.DirectoryWitnesses, `PanZk.Zkvm.ObliviousDirectoryLookup.Request.lookup_premises_met),
  ("LiftUnique", `PanZk.Zkvm.ObliviousDirectoryLookup, `PanZk.Zkvm.ObliviousDirectoryLookup.Request.lift_unique_challenge),
  ("LiftMass", `PanZk.Zkvm.ObliviousDirectoryLookup, `PanZk.Zkvm.ObliviousDirectoryLookup.Request.lift_probe_mass_le),
  ("SampledUnique", `PanZk.Zkvm.DirectoryWitnesses, `PanZk.Zkvm.ObliviousDirectoryLookup.Request.sampledRequest_unique),
  ("Extracts", `PanZk.Zkvm.DirectoryWitnesses, `PanZk.Zkvm.ObliviousDirectoryLookup.Request.openingVerifier_extracts),
  ("Admits", `PanZk.Zkvm.DirectoryWitnesses, `PanZk.Zkvm.ObliviousDirectoryLookup.Request.openingVerifier_admits),
  ("Centres", `PanZk.Zkvm.DirectoryWitnesses, `PanZk.Zkvm.ObliviousDirectoryLookup.Request.centres_decode),
  ("RequestCircuit", `Dreggference.ToprfRequestCircuit, `Dreggference.ToprfRequest.toprfRequestCircuit_sound),
  ("Product", `PanZk.Zkvm.ObliviousDirectoryLookup, `PanZk.Zkvm.ObliviousDirectoryLookup.vpirPreDecryptVerify_completeness),
  ("Check", `PanZk.Zkvm.ObliviousDirectoryLookup, `PanZk.Zkvm.ObliviousDirectoryLookup.vpir_secret_verifier_exact),
  ("Probes", `PanZk.Zkvm.ObliviousDirectoryLookup, `PanZk.Zkvm.ObliviousDirectoryLookup.vpir_independent_probes_exact),
  ("Lifetime", `PanZk.Zkvm.ObliviousDirectoryLookup, `PanZk.Zkvm.ObliviousDirectoryLookup.vpir_stream_bounds),
  ("Abort", `PanZk.Zkvm.ObliviousDirectoryLookup, `PanZk.Zkvm.ObliviousDirectoryLookup.vpir_active_mirror_zero_selective_failure),
  ("Approval", `PanZk.Bushel.SilentPreOnboarding, `PanZk.Bushel.SilentPreOnboarding.rule1_approve_time_incarnation_blocks_quiet_stall),
  ("Refund", `PanZk.Bushel.SilentPreOnboarding, `PanZk.Bushel.SilentPreOnboarding.refund_expired_once_to_sender),
  ("Access", `PanZk.Bushel.SilentPreOnboarding, `PanZk.Bushel.SilentPreOnboarding.seat_requires_approved_lock),
  ("Cache", `PanZk.Bushel.SilentPreOnboarding, `PanZk.Bushel.SilentPreOnboarding.cached_reply_after_any_run),
  ("Puncture", `PanZk.Bushel.SilentPreOnboarding, `PanZk.Bushel.SilentPreOnboarding.ruleP_puncture_prevents_cross_policy_slot_reuse),
  ("Blame", `PanZk.Bushel.SilentPreOnboarding, `PanZk.Bushel.SilentPreOnboarding.modeE_opt_in_blame_honest_never_slashed_and_bad_seed_convicted),
  ("Mask", `PanZk.Bushel.SilentPreOnboarding, `PanZk.Bushel.SilentPreOnboarding.silent_preonboard_zero_send_leak_pRHL),
  ("Layout", `PanZk.Bushel.SilentPreOnboarding, `PanZk.Bushel.SilentPreOnboarding.claimPolicyPreimage_inj),
  ("Graduate", `PanZk.Bushel.SilentPreOnboarding, `PanZk.Bushel.SilentPreOnboarding.graduation_conserves_value_and_pins_self_custody),
  ("Origin", `PanZk.Bushel.SilentPreOnboarding, `PanZk.Bushel.SilentPreOnboarding.graduation_of_send),
  ("Claim", `Dreggference.ObliviousNamingCircuits, `Dreggference.ObliviousNaming.preonboardClaimCircuit_sound),
  ("ClaimWidth", `Dreggference.ObliviousNamingCircuits, `Dreggference.ObliviousNaming.claim_public_length),
  ("Refinement", `Dreggference.ObliviousNamingCircuits, `Dreggference.ObliviousNaming.pqtr16_refines_statement),
  ("Recovery", `Dreggference.ObliviousNamingCircuits, `Dreggference.ObliviousNaming.pqtr16GuardianRecoveryCircuit_sound),
  ("Public", `Dreggference.ObliviousNamingCircuits, `Dreggference.ObliviousNaming.recovery_public_length),
  ("Sizes", `Dreggference.ObliviousNamingCircuits, `Dreggference.ObliviousNaming.namingCircuit_block_sizes),
  ("Open", `PanZk.Bushel.AnonymousGuardianRecovery, `PanZk.Bushel.AnonymousGuardianRecovery.accepted_open_enrolled),
  ("Hidden", `PanZk.Bushel.AnonymousGuardianRecovery, `PanZk.Bushel.AnonymousGuardianRecovery.same_public_words),
  ("Distinct", `PanZk.Bushel.AnonymousGuardianRecovery, `PanZk.Bushel.AnonymousGuardianRecovery.accepted_openings_distinct),
  ("Replay", `PanZk.Bushel.AnonymousGuardianRecovery, `PanZk.Bushel.AnonymousGuardianRecovery.anon_recovery_quorum_sound_and_unreplayable),
  ("Simulation", `PanZk.Bushel.AnonymousGuardianRecovery, `PanZk.Bushel.AnonymousGuardianRecovery.anonRuns_simulates_walletAuthority),
  ("Safety", `PanZk.Bushel.AnonymousGuardianRecovery, `PanZk.Bushel.AnonymousGuardianRecovery.anon_recovery_preserves_veto_bound_and_vault_safety),
  ("Privacy", `PanZk.Bushel.AnonymousGuardianRecovery, `PanZk.Bushel.AnonymousGuardianRecovery.anon_guardian_social_graph_hidden_pRHL),
  ("EventWallet", `PanZk.Bushel.AnonymousGuardianTurns, `PanZk.Bushel.AnonymousGuardianRecovery.event_names_its_wallet),
  ("BookWallet", `PanZk.Bushel.AnonymousGuardianTurns, `PanZk.Bushel.AnonymousGuardianRecovery.book_release_names_its_wallet),
  ("TurnRuns", `PanZk.Bushel.AnonymousGuardianTurns, `PanZk.Bushel.AnonymousGuardianRecovery.turnRuns_anonRuns),
  ("LaneByProof", `PanZk.Bushel.AnonymousGuardianTurns, `PanZk.Bushel.AnonymousGuardianRecovery.turn_takes_a_lane_by_proof),
  ("Standing", `PanZk.Bushel.AnonymousGuardianTurns, `PanZk.Bushel.AnonymousGuardianRecovery.standing_request_kept),
  ("ThreeTurns", `PanZk.Bushel.AnonymousGuardianTurns, `PanZk.Bushel.AnonymousGuardianRecovery.recovery_in_three_turns),
  ("WireComplete", `Dsig.Crypto.PqMultiKeyFmd, `Dsig.Crypto.PqMultiKeyFmd.wire_complete),
  ("ForeignRate", `Dsig.Crypto.PqMultiKeyFmd, `Dsig.Crypto.PqMultiKeyFmd.foreign_flag_exact_composite_rate),
  ("Isolation", `Dsig.Crypto.PqMultiKeyFmd, `Dsig.Crypto.PqMultiKeyFmd.coalition_key_isolation),
  ("Ambiguity", `Dsig.Crypto.PqMultiKeyFmd, `Dsig.Crypto.PqMultiKeyFmd.detection_ambiguity_cpa),
  ("Bucket", `Dsig.Crypto.PqMultiKeyFmd, `Dsig.Crypto.PqMultiKeyFmd.own_residual_near_bucket),
  ("Pin", `PanZk.Zkvm.ObliviousDirectoryLookup, `PanZk.Zkvm.ObliviousDirectoryLookup.local_petname_immune_to_directory_rename),
  ("Mount", `PanZk.Zkvm.DirectoryTree, `PanZk.Zkvm.DirectoryTree.path_within_every_mount)
]

/-- Modules whose theorems are listed by name only (the inventory a reader of the paper chooses from). -/
def inventory : Array Name := #[
  `PanZk.Zkvm.ObliviousDirectoryAccount, `PanZk.Zkvm.ObliviousDirectoryLookup, `PanZk.Zkvm.DirectoryWitnesses,
  `PanZk.Zkvm.DirectoryTree,
  `PanZk.Bushel.SilentPreOnboarding, `PanZk.Bushel.AnonymousGuardianRecovery, `PanZk.Bushel.AnonymousGuardianTurns,
  `Dsig.Crypto.PqMultiKeyFmd, `Dreggference.ObliviousNaming, `Dreggference.ObliviousNamingLookup,
  `Dreggference.ObliviousNamingCircuits, `Dreggference.ToprfRequestCircuit]

/-- Escape TeX. Identifiers can break after dots and underscores. -/
def texChar : Char → String
  | '\\' => "\\textbackslash{}" | '{' => "\\{" | '}' => "\\}" | '%' => "\\%" | '&' => "\\&"
  | '#' => "\\#" | '$' => "\\$" | '_' => "\\_\\allowbreak{}" | '.' => ".\\allowbreak{}"
  | '~' => "\\textasciitilde{}" | '^' => "\\textasciicircum{}" | '\'' => "\\textquotesingle{}"
  | ' ' => "\\ " | '\n' => "\\\\\n" | '-' => "{-}" | '`' => "\\textasciigrave{}"
  | '|' => "\\textbar{}" | '"' => "\\textquotedbl{}"
  | '<' => "\\ensuremath{<}" | '>' => "\\ensuremath{>}" | '↑' => "\\ensuremath{\\uparrow}"
  | '∀' => "\\ensuremath{\\forall}" | '∃' => "\\ensuremath{\\exists}" | '→' => "\\ensuremath{\\to}"
  | '←' => "\\ensuremath{\\leftarrow}"
  | '↦' => "\\ensuremath{\\mapsto}" | '↔' => "\\ensuremath{\\leftrightarrow}" | '¬' => "\\ensuremath{\\neg}"
  | '∧' => "\\ensuremath{\\land}" | '∨' => "\\ensuremath{\\lor}" | '≠' => "\\ensuremath{\\ne}"
  | '≤' => "\\ensuremath{\\le}" | '≥' => "\\ensuremath{\\ge}" | '∈' => "\\ensuremath{\\in}"
  | '∉' => "\\ensuremath{\\notin}" | '⊆' => "\\ensuremath{\\subseteq}" | '∪' => "\\ensuremath{\\cup}"
  | '∩' => "\\ensuremath{\\cap}" | '⊕' => "\\ensuremath{\\oplus}" | '▸' => "\\ensuremath{\\triangleright}"
  | '×' => "\\ensuremath{\\times}" | '∘' => "\\ensuremath{\\circ}" | '·' => "\\ensuremath{\\cdot}"
  | '⟨' => "\\ensuremath{\\langle}" | '⟩' => "\\ensuremath{\\rangle}" | '∣' => "\\ensuremath{\\mid}"
  | 'ℤ' => "\\ensuremath{\\mathbb{Z}}" | 'ℕ' => "\\ensuremath{\\mathbb{N}}" | '∅' => "\\ensuremath{\\emptyset}"
  | 'ℚ' => "\\ensuremath{\\mathbb{Q}}" | '∑' => "\\ensuremath{\\sum}" | '∏' => "\\ensuremath{\\prod}"
  | '⊢' => "\\ensuremath{\\vdash}" | '⊤' => "\\ensuremath{\\top}" | '⊥' => "\\ensuremath{\\bot}"
  | '≡' => "\\ensuremath{\\equiv}" | '≈' => "\\ensuremath{\\approx}" | '∖' => "\\ensuremath{\\setminus}"
  | '⁻' => "\\ensuremath{{}^{-}}" | '¹' => "\\ensuremath{{}^{1}}" | '²' => "\\ensuremath{{}^{2}}"
  | '⌊' => "\\ensuremath{\\lfloor}" | '⌋' => "\\ensuremath{\\rfloor}"
  | '⌈' => "\\ensuremath{\\lceil}" | '⌉' => "\\ensuremath{\\rceil}"
  | '‖' => "\\ensuremath{\\Vert}" | '∞' => "\\ensuremath{\\infty}" | '⋆' => "\\ensuremath{\\star}"
  | '⁅' => "[" | '⁆' => "]" | '«' => "" | '»' => ""
  | 'σ' => "\\ensuremath{\\sigma}" | 'α' => "\\ensuremath{\\alpha}" | 'β' => "\\ensuremath{\\beta}"
  | 'γ' => "\\ensuremath{\\gamma}" | 'ε' => "\\ensuremath{\\varepsilon}" | 'κ' => "\\ensuremath{\\kappa}"
  | 'μ' => "\\ensuremath{\\mu}" | 'ν' => "\\ensuremath{\\nu}" | 'π' => "\\ensuremath{\\pi}"
  | 'τ' => "\\ensuremath{\\tau}" | 'φ' => "\\ensuremath{\\varphi}" | 'χ' => "\\ensuremath{\\chi}"
  | 'ψ' => "\\ensuremath{\\psi}" | 'ω' => "\\ensuremath{\\omega}" | 'θ' => "\\ensuremath{\\theta}"
  | 'η' => "\\ensuremath{\\eta}" | 'ξ' => "\\ensuremath{\\xi}" | 'ι' => "\\ensuremath{\\iota}"
  | 'Γ' => "\\ensuremath{\\Gamma}" | 'ρ' => "\\ensuremath{\\rho}" | 'δ' => "\\ensuremath{\\delta}"
  | 'Δ' => "\\ensuremath{\\Delta}" | 'Σ' => "\\ensuremath{\\Sigma}" | 'Π' => "\\ensuremath{\\Pi}"
  | 'Φ' => "\\ensuremath{\\Phi}" | 'Ω' => "\\ensuremath{\\Omega}"
  | 'λ' => "\\ensuremath{\\lambda}" | 'ᶠ' => "\\ensuremath{{}^f}"
  | '₀' => "\\ensuremath{{}_0}" | '₁' => "\\ensuremath{{}_1}" | '₂' => "\\ensuremath{{}_2}"
  | '₃' => "\\ensuremath{{}_3}" | '₄' => "\\ensuremath{{}_4}" | '₅' => "\\ensuremath{{}_5}"
  | '₆' => "\\ensuremath{{}_6}" | '₇' => "\\ensuremath{{}_7}" | '₈' => "\\ensuremath{{}_8}"
  | '₉' => "\\ensuremath{{}_9}" | 'ₙ' => "\\ensuremath{{}_n}" | 'ₘ' => "\\ensuremath{{}_m}" | 'ᵢ' => "\\ensuremath{{}_i}" | 'ⱼ' => "\\ensuremath{{}_j}"
  | 'ₖ' => "\\ensuremath{{}_k}" | 'ₛ' => "\\ensuremath{{}_s}" | 'ₜ' => "\\ensuremath{{}_t}" | 'ₗ' => "\\ensuremath{{}_l}" | 'ᵣ' => "\\ensuremath{{}_r}" | '✝' => "\\ensuremath{{}^\\dagger}"
  | c => String.singleton c

def opens : List Name := [
  `PanZk.Zkvm.ObliviousDirectoryAccount, `PanZk.Zkvm.ObliviousDirectoryLookup,
  `PanZk.Zkvm.ObliviousDirectoryLookup.Request,
  `PanZk.Bushel.SilentPreOnboarding, `PanZk.Bushel.AnonymousGuardianRecovery,
  `Dsig.Crypto.PqMultiKeyFmd, `Dreggference.ObliviousNaming, `Dreggference.ToprfRequest,
  `PanZk.Bushel, `PanZk.Zkvm, `Dsig, `Dsig.Prelude, `Dsig.Crypto, `Dreggference]

def signature (env : Environment) (mod decl : Name) : IO (String × String × List Name) := do
  let some (.thmInfo _) := env.find? decl | throw <| IO.userError s!"Missing theorem {decl}"
  unless env.getModuleIdxFor? decl == env.getModuleIdx? mod do
    throw <| IO.userError s!"{decl} is defined outside {mod}"
  let ctx : Core.Context := {
    fileName := "<paper>", fileMap := .ofString "", maxHeartbeats := 0
    options := Options.empty.setBool `pp.unicode.fun true |>.setBool `pp.proofs false
    openDecls := (mod :: opens).map (.simple · [])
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
    return (s, t, axs)

def modules : Array Name :=
  targets.foldl (fun mods (_, mod, _) => if mods.contains mod then mods else mods.push mod) #[]

/-- The source file of a module, relative to `dreggference/lean`. -/
def sourceOf (mod : Name) : String × String :=
  let rel := mod.toString.replace "." "/" ++ ".lean"
  match mod.getRoot with
  | `PanZk => ("panzk/lean/" ++ rel, "../../panzk/lean/" ++ rel)
  | `Dsig => ("dsig-v2/lean/" ++ rel, "../../dsig-v2/lean/" ++ rel)
  | _ => ("dreggference/lean/" ++ rel, rel)

/-- A failed box is reported in place and fails the run at the end, after every other box is printed. -/
def extract (env : Environment) : IO (String × String × Nat) := do
  let mut plain := ""
  let mut body := "% Generated from .olean files by docs/papers/names-nobody-can-list/ExtractTheorems.lean\n"
  let mut bad := 0
  for mod in modules do
    let (shown, path) := sourceOf mod
    let blob ← IO.Process.run { cmd := "git", args := #["hash-object", "--no-filters", path] }
    body := body ++ s!"% source {shown} {blob.trimAscii}\n"
    plain := plain ++ s!"-- source {shown} {blob.trimAscii}\n"
  for (label, mod, decl) in targets do
    match ← (signature env mod decl).toBaseIO with
    | .ok (s, t, axs) =>
      plain := plain ++ s!"\n-- [{label}] {mod} axioms {axs}\n{s}\n"
      body := body ++ s!"% declaration {label} {mod} {decl}\n% axioms {label} {axs}\n" ++
        "\\newcommand{\\Lean" ++ label ++ "}{\\begin{leanbox}\n" ++ t ++ "\n\\end{leanbox}}\n"
    | .error e =>
      bad := bad + 1
      plain := plain ++ s!"\n-- ERROR [{label}] {decl}: {e}\n"
      body := body ++ s!"% ERROR {label} {decl}: {e}\n"
  -- Every theorem of the inventory modules, by name, so that a renamed target is found.
  for mod in inventory do
    let some idx := env.getModuleIdx? mod | continue
    plain := plain ++ s!"\n-- theorems of {mod}\n"
    let names := env.constants.fold (init := (#[] : Array Name)) fun acc n ci =>
      match ci with
      | ConstantInfo.thmInfo _ =>
        if env.getModuleIdxFor? n == some idx && !n.isInternal then acc.push n else acc
      | _ => acc
    for n in names.qsort (fun a b => a.toString < b.toString) do
      plain := plain ++ s!"--   {n}\n"
  return (plain, body ++ s!"% boxes {targets.size - bad} of {targets.size} from {modules.size} modules\n", bad)

end NamingPaper

run_cmd do
  let (plain, body, bad) ← NamingPaper.extract (← Lean.getEnv)
  IO.println "%%%PLAIN-BEGIN"
  IO.print plain
  IO.println "%%%TEX-BEGIN"
  IO.print body
  IO.println "%%%END"
  if bad != 0 then throwError "{bad} theorem boxes failed"
