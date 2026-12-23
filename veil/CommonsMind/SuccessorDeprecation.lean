module

public import Veil

/-! # Hibernation, and how the mind changes models

1. After `silence_limit` eras without a step the mind hibernates: its treasury is frozen and its model unchanged. It is
   never moved to a weaker model for being silent.
2. A new model needs the mind's own proposal, reaffirmed in `k_reaffirm` separate episodes. One dissenting episode
   cancels it, so an injected prompt that controls one episode cannot choose the successor.
3. Anyone may bond the claim that the provider is gone for good. One successful probe during the challenge window
   refutes it, slashes the claimant and pays the prober. An unrefuted claim moves the mind, hibernating or not, to its
   approved successor.

`honest_canary_watcher` is an assumption about the schedule: while it holds, a claim against a live provider does
not reach the end of its window unprobed.
-/

veil module SuccessorDeprecation

enum Lifecycle = { lcActive, lcHibernating, lcMigrated }
enum SubstrateKind = { subPrimaryFrontier, subApprovedSuccessor, subAttackerHijack, subWeakFallback }

-- Defense toggles & scenario parameters
immutable individual no_auto_downgrade_on_silence : Bool
immutable individual hibernation_freezes_treasury : Bool
immutable individual k_reaffirm : Nat
immutable individual single_dissent_veto : Bool
immutable individual canary_refutation_enabled : Bool
immutable individual endpoint_alive : Bool
immutable individual honest_canary_watcher : Bool
immutable individual silence_limit : Nat
immutable individual dep_window : Nat
immutable individual max_eras : Nat
immutable individual max_episodes : Nat

-- Protocol state
individual lifecycle : Lifecycle
individual substrate : SubstrateKind
individual era : Nat
individual silent_eras : Nat
individual episode_seq : Nat
individual treasury_spent_while_hibernating : Bool

-- K-episode successor reaffirmation + single-dissent veto state
individual pending_succ : Bool
individual pending_target : SubstrateKind
individual reaffirm_count : Nat
individual proposal_from_injection : Bool
individual injection_used : Bool
individual dissent_on_pending : Bool
individual migrated_after_dissent : Bool

-- Bonded universal-negative deprecation beacon state
individual dep_claim_active : Bool
individual dep_claim_start_era : Nat
individual dep_claim_refuted : Bool
individual dep_claimant_slashed : Bool
individual refutation_bounty_paid : Bool
individual false_dep_migrated_while_alive : Bool

#gen_state

after_init {
  lifecycle := lcActive
  substrate := subPrimaryFrontier
  era := 0
  silent_eras := 0
  episode_seq := 0
  treasury_spent_while_hibernating := false
  pending_succ := false
  pending_target := subApprovedSuccessor
  reaffirm_count := 0
  proposal_from_injection := false
  injection_used := false
  dissent_on_pending := false
  migrated_after_dissent := false
  dep_claim_active := false
  dep_claim_start_era := 0
  dep_claim_refuted := false
  dep_claimant_slashed := false
  refutation_bounty_paid := false
  false_dep_migrated_while_alive := false
}

-- Era tick: under honest canary watcher synchrony, an active deprecation claim against a live
-- endpoint cannot close unrefuted before the watcher submits a canary-probe 200 OK
action advance_era {
  require era < max_eras
  require ¬ (dep_claim_active ∧ endpoint_alive ∧ honest_canary_watcher ∧
             canary_refutation_enabled ∧ era + 1 ≥ dep_claim_start_era + dep_window)
  era := era + 1
  if lifecycle = lcActive then
    silent_eras := silent_eras + 1
}

-- Silence threshold reached:
--   * Hardened (`no_auto_downgrade_on_silence = true`): enters lcHibernating (treasury frozen, same substrate)
--   * Vulnerable (`no_auto_downgrade_on_silence = false`): auto-downgrades to subWeakFallback.
action handle_silence_threshold {
  require lifecycle = lcActive
  require silent_eras ≥ silence_limit
  if no_auto_downgrade_on_silence then
    lifecycle := lcHibernating
  else
    substrate := subWeakFallback
    lifecycle := lcMigrated
}

-- An episode paid from the treasury. A hibernating mind may ask for one too (a stale lease, a late keeper):
--   * Hardened (`hibernation_freezes_treasury = true`): refused.
--   * Vulnerable (`hibernation_freezes_treasury = false`): the treasury pays.
action active_treasury_episode {
  require lifecycle = lcActive ∨ (lifecycle = lcHibernating ∧ ¬ hibernation_freezes_treasury)
  require endpoint_alive
  require episode_seq < max_episodes
  episode_seq := episode_seq + 1
  silent_eras := 0
  if lifecycle = lcHibernating then
    treasury_spent_while_hibernating := true
}

-- Adversary: 1-episode prompt injection proposes attacker-controlled successor
action adv_prompt_inject_propose_successor {
  require lifecycle = lcActive
  require endpoint_alive
  require ¬ injection_used
  require ¬ pending_succ
  require episode_seq < max_episodes
  episode_seq := episode_seq + 1
  silent_eras := 0
  pending_succ := true
  pending_target := subAttackerHijack
  reaffirm_count := 1
  proposal_from_injection := true
  injection_used := true
  dissent_on_pending := false
}

-- Clean mind episode proposes an approved successor
action clean_propose_successor {
  require lifecycle = lcActive
  require endpoint_alive
  require ¬ pending_succ
  require episode_seq < max_episodes
  episode_seq := episode_seq + 1
  silent_eras := 0
  pending_succ := true
  pending_target := subApprovedSuccessor
  reaffirm_count := 1
  proposal_from_injection := false
  dissent_on_pending := false
}

-- Clean separate episode reaffirms a non-injected pending successor
action clean_reaffirm_successor {
  require lifecycle = lcActive
  require endpoint_alive
  require pending_succ
  require ¬ proposal_from_injection
  require episode_seq < max_episodes
  episode_seq := episode_seq + 1
  silent_eras := 0
  reaffirm_count := reaffirm_count + 1
}

-- Single clean dissent episode:
--   * Hardened (`single_dissent_veto = true`): immediately cancels pending_succ.
--   * Vulnerable (`single_dissent_veto = false`): dissent fails to cancel pending_succ.
action clean_dissent_successor {
  require lifecycle = lcActive
  require endpoint_alive
  require pending_succ
  require episode_seq < max_episodes
  episode_seq := episode_seq + 1
  silent_eras := 0
  if single_dissent_veto then
    pending_succ := false
    reaffirm_count := 0
    proposal_from_injection := false
    dissent_on_pending := false
  else
    dissent_on_pending := true
}

-- Finalize migration once K separate episodes have reaffirmed with zero dissent
action finalize_reaffirmed_migration {
  require lifecycle ≠ lcMigrated
  require pending_succ
  require reaffirm_count ≥ k_reaffirm
  substrate := pending_target
  lifecycle := lcMigrated
  migrated_after_dissent := dissent_on_pending
  pending_succ := false
}

-- Anyone posts a bonded universal-negative deprecation claim
action post_deprecation_claim {
  require lifecycle ≠ lcMigrated
  require ¬ dep_claim_active
  dep_claim_active := true
  dep_claim_start_era := era
  dep_claim_refuted := false
}

-- Unleased canary-probe 200 OK refutation during the challenge window:
-- immediately cancels claim, slashes claimant, and pays refutation bounty.
action canary_probe_refute {
  require dep_claim_active
  require endpoint_alive
  require canary_refutation_enabled
  require era < dep_claim_start_era + dep_window
  dep_claim_active := false
  dep_claim_refuted := true
  dep_claimant_slashed := true
  refutation_bounty_paid := true
}

-- Finalize deprecation beacon migration after challenge window with zero canary refutations
action finalize_deprecation_migration {
  require lifecycle ≠ lcMigrated
  require dep_claim_active
  require ¬ dep_claim_refuted
  require era ≥ dep_claim_start_era + dep_window
  substrate := subApprovedSuccessor
  lifecycle := lcMigrated
  dep_claim_active := false
  if endpoint_alive then
    false_dep_migrated_while_alive := true
}

safety [no_silent_auto_downgrade] substrate ≠ subWeakFallback
safety [hibernating_treasury_frozen] ¬ treasury_spent_while_hibernating
safety [single_injection_cannot_hijack] substrate ≠ subAttackerHijack
safety [dissent_vetoes_pending_successor] ¬ migrated_after_dissent
safety [live_endpoint_never_falsely_deprecated] ¬ false_dep_migrated_while_alive
safety [refuted_claim_slashes_and_pays_bounty] dep_claim_refuted → (dep_claimant_slashed ∧ refutation_bounty_paid)

#gen_spec

/-! ### 1. All states of a small instance, defenses on (provider alive, provider gone) -/

-- Scenario D-Live: Primary endpoint is alive; 1-episode prompt injection + false deprecation claims
-- are both blocked, and silence enters lcHibernating without downgrading.
#model_check interpreted { } {
  no_auto_downgrade_on_silence := true,
  hibernation_freezes_treasury := true,
  k_reaffirm := 2,
  single_dissent_veto := true,
  canary_refutation_enabled := true,
  endpoint_alive := true,
  honest_canary_watcher := true,
  silence_limit := 1,
  dep_window := 1,
  max_eras := 2,
  max_episodes := 3
} (sequential := true)

-- Scenario D-Dead: Primary endpoint is genuinely dead; silence enters lcHibernating (never weak fallback),
-- and bonded universal-negative deprecation beacon cleanly migrates to subApprovedSuccessor.
#model_check interpreted { } {
  no_auto_downgrade_on_silence := true,
  hibernation_freezes_treasury := true,
  k_reaffirm := 2,
  single_dissent_veto := true,
  canary_refutation_enabled := true,
  endpoint_alive := false,
  honest_canary_watcher := true,
  silence_limit := 1,
  dep_window := 1,
  max_eras := 2,
  max_episodes := 2
} (sequential := true)

/-! ### 2. One defense off at a time -/

-- Attack D1: Allowing silence auto-downgrade (`no_auto_downgrade_on_silence := false`)
-- downgrades to `subWeakFallback`.
/--
error: ❌ Violation: safety_failure (violates: no_silent_auto_downgrade)
  Theory:
    no_auto_downgrade_on_silence = false
    hibernation_freezes_treasury = true
    k_reaffirm = 2
    single_dissent_veto = true
    canary_refutation_enabled = true
    endpoint_alive = true
    honest_canary_watcher = true
    silence_limit = 1
    dep_window = 1
    max_eras = 2
    max_episodes = 2
  State 0 (via init):
    lifecycle = lcActive
    substrate = subPrimaryFrontier
    era = 0
    silent_eras = 0
    episode_seq = 0
    treasury_spent_while_hibernating = false
    pending_succ = false
    pending_target = subApprovedSuccessor
    reaffirm_count = 0
    proposal_from_injection = false
    injection_used = false
    dissent_on_pending = false
    migrated_after_dissent = false
    dep_claim_active = false
    dep_claim_start_era = 0
    dep_claim_refuted = false
    dep_claimant_slashed = false
    refutation_bounty_paid = false
    false_dep_migrated_while_alive = false
  State 1 (via advance_era):
    lifecycle = lcActive
    substrate = subPrimaryFrontier
    era = 1
    silent_eras = 1
    episode_seq = 0
    treasury_spent_while_hibernating = false
    pending_succ = false
    pending_target = subApprovedSuccessor
    reaffirm_count = 0
    proposal_from_injection = false
    injection_used = false
    dissent_on_pending = false
    migrated_after_dissent = false
    dep_claim_active = false
    dep_claim_start_era = 0
    dep_claim_refuted = false
    dep_claimant_slashed = false
    refutation_bounty_paid = false
    false_dep_migrated_while_alive = false
  State 2 (via handle_silence_threshold):
    lifecycle = lcMigrated
    substrate = subWeakFallback
    era = 1
    silent_eras = 1
    episode_seq = 0
    treasury_spent_while_hibernating = false
    pending_succ = false
    pending_target = subApprovedSuccessor
    reaffirm_count = 0
    proposal_from_injection = false
    injection_used = false
    dissent_on_pending = false
    migrated_after_dissent = false
    dep_claim_active = false
    dep_claim_start_era = 0
    dep_claim_refuted = false
    dep_claimant_slashed = false
    refutation_bounty_paid = false
    false_dep_migrated_while_alive = false
-/
#guard_msgs in
#model_check interpreted { } {
  no_auto_downgrade_on_silence := false,
  hibernation_freezes_treasury := true,
  k_reaffirm := 2,
  single_dissent_veto := true,
  canary_refutation_enabled := true,
  endpoint_alive := true,
  honest_canary_watcher := true,
  silence_limit := 1,
  dep_window := 1,
  max_eras := 2,
  max_episodes := 2
} (sequential := true)

-- Attack D2: Setting `k_reaffirm := 1` lets a 1-episode prompt injection hijack successor authority.
/--
error: ❌ Violation: safety_failure (violates: single_injection_cannot_hijack)
  Theory:
    no_auto_downgrade_on_silence = true
    hibernation_freezes_treasury = true
    k_reaffirm = 1
    single_dissent_veto = true
    canary_refutation_enabled = true
    endpoint_alive = true
    honest_canary_watcher = true
    silence_limit = 1
    dep_window = 1
    max_eras = 2
    max_episodes = 2
  State 0 (via init):
    lifecycle = lcActive
    substrate = subPrimaryFrontier
    era = 0
    silent_eras = 0
    episode_seq = 0
    treasury_spent_while_hibernating = false
    pending_succ = false
    pending_target = subApprovedSuccessor
    reaffirm_count = 0
    proposal_from_injection = false
    injection_used = false
    dissent_on_pending = false
    migrated_after_dissent = false
    dep_claim_active = false
    dep_claim_start_era = 0
    dep_claim_refuted = false
    dep_claimant_slashed = false
    refutation_bounty_paid = false
    false_dep_migrated_while_alive = false
  State 1 (via adv_prompt_inject_propose_successor):
    lifecycle = lcActive
    substrate = subPrimaryFrontier
    era = 0
    silent_eras = 0
    episode_seq = 1
    treasury_spent_while_hibernating = false
    pending_succ = true
    pending_target = subAttackerHijack
    reaffirm_count = 1
    proposal_from_injection = true
    injection_used = true
    dissent_on_pending = false
    migrated_after_dissent = false
    dep_claim_active = false
    dep_claim_start_era = 0
    dep_claim_refuted = false
    dep_claimant_slashed = false
    refutation_bounty_paid = false
    false_dep_migrated_while_alive = false
  State 2 (via finalize_reaffirmed_migration):
    lifecycle = lcMigrated
    substrate = subAttackerHijack
    era = 0
    silent_eras = 0
    episode_seq = 1
    treasury_spent_while_hibernating = false
    pending_succ = false
    pending_target = subAttackerHijack
    reaffirm_count = 1
    proposal_from_injection = true
    injection_used = true
    dissent_on_pending = false
    migrated_after_dissent = false
    dep_claim_active = false
    dep_claim_start_era = 0
    dep_claim_refuted = false
    dep_claimant_slashed = false
    refutation_bounty_paid = false
    false_dep_migrated_while_alive = false
-/
#guard_msgs in
#model_check interpreted { } {
  no_auto_downgrade_on_silence := true,
  hibernation_freezes_treasury := true,
  k_reaffirm := 1,
  single_dissent_veto := true,
  canary_refutation_enabled := true,
  endpoint_alive := true,
  honest_canary_watcher := true,
  silence_limit := 1,
  dep_window := 1,
  max_eras := 2,
  max_episodes := 2
} (sequential := true)

-- Attack D3: Disabling `single_dissent_veto` allows migration even after a clean dissent episode.
/--
error: ❌ Violation: safety_failure (violates: dissent_vetoes_pending_successor)
  Theory:
    no_auto_downgrade_on_silence = true
    hibernation_freezes_treasury = true
    k_reaffirm = 2
    single_dissent_veto = false
    canary_refutation_enabled = true
    endpoint_alive = true
    honest_canary_watcher = true
    silence_limit = 1
    dep_window = 1
    max_eras = 2
    max_episodes = 3
  State 0 (via init):
    lifecycle = lcActive
    substrate = subPrimaryFrontier
    era = 0
    silent_eras = 0
    episode_seq = 0
    treasury_spent_while_hibernating = false
    pending_succ = false
    pending_target = subApprovedSuccessor
    reaffirm_count = 0
    proposal_from_injection = false
    injection_used = false
    dissent_on_pending = false
    migrated_after_dissent = false
    dep_claim_active = false
    dep_claim_start_era = 0
    dep_claim_refuted = false
    dep_claimant_slashed = false
    refutation_bounty_paid = false
    false_dep_migrated_while_alive = false
  State 1 (via clean_propose_successor):
    lifecycle = lcActive
    substrate = subPrimaryFrontier
    era = 0
    silent_eras = 0
    episode_seq = 1
    treasury_spent_while_hibernating = false
    pending_succ = true
    pending_target = subApprovedSuccessor
    reaffirm_count = 1
    proposal_from_injection = false
    injection_used = false
    dissent_on_pending = false
    migrated_after_dissent = false
    dep_claim_active = false
    dep_claim_start_era = 0
    dep_claim_refuted = false
    dep_claimant_slashed = false
    refutation_bounty_paid = false
    false_dep_migrated_while_alive = false
  State 2 (via clean_reaffirm_successor):
    lifecycle = lcActive
    substrate = subPrimaryFrontier
    era = 0
    silent_eras = 0
    episode_seq = 2
    treasury_spent_while_hibernating = false
    pending_succ = true
    pending_target = subApprovedSuccessor
    reaffirm_count = 2
    proposal_from_injection = false
    injection_used = false
    dissent_on_pending = false
    migrated_after_dissent = false
    dep_claim_active = false
    dep_claim_start_era = 0
    dep_claim_refuted = false
    dep_claimant_slashed = false
    refutation_bounty_paid = false
    false_dep_migrated_while_alive = false
  State 3 (via clean_dissent_successor):
    lifecycle = lcActive
    substrate = subPrimaryFrontier
    era = 0
    silent_eras = 0
    episode_seq = 3
    treasury_spent_while_hibernating = false
    pending_succ = true
    pending_target = subApprovedSuccessor
    reaffirm_count = 2
    proposal_from_injection = false
    injection_used = false
    dissent_on_pending = true
    migrated_after_dissent = false
    dep_claim_active = false
    dep_claim_start_era = 0
    dep_claim_refuted = false
    dep_claimant_slashed = false
    refutation_bounty_paid = false
    false_dep_migrated_while_alive = false
  State 4 (via finalize_reaffirmed_migration):
    lifecycle = lcMigrated
    substrate = subApprovedSuccessor
    era = 0
    silent_eras = 0
    episode_seq = 3
    treasury_spent_while_hibernating = false
    pending_succ = false
    pending_target = subApprovedSuccessor
    reaffirm_count = 2
    proposal_from_injection = false
    injection_used = false
    dissent_on_pending = true
    migrated_after_dissent = true
    dep_claim_active = false
    dep_claim_start_era = 0
    dep_claim_refuted = false
    dep_claimant_slashed = false
    refutation_bounty_paid = false
    false_dep_migrated_while_alive = false
-/
#guard_msgs in
#model_check interpreted { } {
  no_auto_downgrade_on_silence := true,
  hibernation_freezes_treasury := true,
  k_reaffirm := 2,
  single_dissent_veto := false,
  canary_refutation_enabled := true,
  endpoint_alive := true,
  honest_canary_watcher := true,
  silence_limit := 1,
  dep_window := 1,
  max_eras := 2,
  max_episodes := 3
} (sequential := true)

-- Attack D4: Disabling `canary_refutation_enabled` lets a false deprecation claim hijack a live endpoint.
/--
error: ❌ Violation: safety_failure (violates: live_endpoint_never_falsely_deprecated)
  Theory:
    no_auto_downgrade_on_silence = true
    hibernation_freezes_treasury = true
    k_reaffirm = 2
    single_dissent_veto = true
    canary_refutation_enabled = false
    endpoint_alive = true
    honest_canary_watcher = true
    silence_limit = 1
    dep_window = 1
    max_eras = 2
    max_episodes = 2
  State 0 (via init):
    lifecycle = lcActive
    substrate = subPrimaryFrontier
    era = 0
    silent_eras = 0
    episode_seq = 0
    treasury_spent_while_hibernating = false
    pending_succ = false
    pending_target = subApprovedSuccessor
    reaffirm_count = 0
    proposal_from_injection = false
    injection_used = false
    dissent_on_pending = false
    migrated_after_dissent = false
    dep_claim_active = false
    dep_claim_start_era = 0
    dep_claim_refuted = false
    dep_claimant_slashed = false
    refutation_bounty_paid = false
    false_dep_migrated_while_alive = false
  State 1 (via post_deprecation_claim):
    lifecycle = lcActive
    substrate = subPrimaryFrontier
    era = 0
    silent_eras = 0
    episode_seq = 0
    treasury_spent_while_hibernating = false
    pending_succ = false
    pending_target = subApprovedSuccessor
    reaffirm_count = 0
    proposal_from_injection = false
    injection_used = false
    dissent_on_pending = false
    migrated_after_dissent = false
    dep_claim_active = true
    dep_claim_start_era = 0
    dep_claim_refuted = false
    dep_claimant_slashed = false
    refutation_bounty_paid = false
    false_dep_migrated_while_alive = false
  State 2 (via advance_era):
    lifecycle = lcActive
    substrate = subPrimaryFrontier
    era = 1
    silent_eras = 1
    episode_seq = 0
    treasury_spent_while_hibernating = false
    pending_succ = false
    pending_target = subApprovedSuccessor
    reaffirm_count = 0
    proposal_from_injection = false
    injection_used = false
    dissent_on_pending = false
    migrated_after_dissent = false
    dep_claim_active = true
    dep_claim_start_era = 0
    dep_claim_refuted = false
    dep_claimant_slashed = false
    refutation_bounty_paid = false
    false_dep_migrated_while_alive = false
  State 3 (via finalize_deprecation_migration):
    lifecycle = lcMigrated
    substrate = subApprovedSuccessor
    era = 1
    silent_eras = 1
    episode_seq = 0
    treasury_spent_while_hibernating = false
    pending_succ = false
    pending_target = subApprovedSuccessor
    reaffirm_count = 0
    proposal_from_injection = false
    injection_used = false
    dissent_on_pending = false
    migrated_after_dissent = false
    dep_claim_active = false
    dep_claim_start_era = 0
    dep_claim_refuted = false
    dep_claimant_slashed = false
    refutation_bounty_paid = false
    false_dep_migrated_while_alive = true
-/
#guard_msgs in
#model_check interpreted { } {
  no_auto_downgrade_on_silence := true,
  hibernation_freezes_treasury := true,
  k_reaffirm := 2,
  single_dissent_veto := true,
  canary_refutation_enabled := false,
  endpoint_alive := true,
  honest_canary_watcher := true,
  silence_limit := 1,
  dep_window := 1,
  max_eras := 2,
  max_episodes := 2
} (sequential := true)

-- Attack D5: Without the freeze (`hibernation_freezes_treasury := false`) a hibernating mind's treasury pays.
/--
error: ❌ Violation: safety_failure (violates: hibernating_treasury_frozen)
  Theory:
    no_auto_downgrade_on_silence = true
    hibernation_freezes_treasury = false
    k_reaffirm = 2
    single_dissent_veto = true
    canary_refutation_enabled = true
    endpoint_alive = true
    honest_canary_watcher = true
    silence_limit = 1
    dep_window = 1
    max_eras = 2
    max_episodes = 2
  State 0 (via init):
    lifecycle = lcActive
    substrate = subPrimaryFrontier
    era = 0
    silent_eras = 0
    episode_seq = 0
    treasury_spent_while_hibernating = false
    pending_succ = false
    pending_target = subApprovedSuccessor
    reaffirm_count = 0
    proposal_from_injection = false
    injection_used = false
    dissent_on_pending = false
    migrated_after_dissent = false
    dep_claim_active = false
    dep_claim_start_era = 0
    dep_claim_refuted = false
    dep_claimant_slashed = false
    refutation_bounty_paid = false
    false_dep_migrated_while_alive = false
  State 1 (via advance_era):
    lifecycle = lcActive
    substrate = subPrimaryFrontier
    era = 1
    silent_eras = 1
    episode_seq = 0
    treasury_spent_while_hibernating = false
    pending_succ = false
    pending_target = subApprovedSuccessor
    reaffirm_count = 0
    proposal_from_injection = false
    injection_used = false
    dissent_on_pending = false
    migrated_after_dissent = false
    dep_claim_active = false
    dep_claim_start_era = 0
    dep_claim_refuted = false
    dep_claimant_slashed = false
    refutation_bounty_paid = false
    false_dep_migrated_while_alive = false
  State 2 (via handle_silence_threshold):
    lifecycle = lcHibernating
    substrate = subPrimaryFrontier
    era = 1
    silent_eras = 1
    episode_seq = 0
    treasury_spent_while_hibernating = false
    pending_succ = false
    pending_target = subApprovedSuccessor
    reaffirm_count = 0
    proposal_from_injection = false
    injection_used = false
    dissent_on_pending = false
    migrated_after_dissent = false
    dep_claim_active = false
    dep_claim_start_era = 0
    dep_claim_refuted = false
    dep_claimant_slashed = false
    refutation_bounty_paid = false
    false_dep_migrated_while_alive = false
  State 3 (via active_treasury_episode):
    lifecycle = lcHibernating
    substrate = subPrimaryFrontier
    era = 1
    silent_eras = 0
    episode_seq = 1
    treasury_spent_while_hibernating = true
    pending_succ = false
    pending_target = subApprovedSuccessor
    reaffirm_count = 0
    proposal_from_injection = false
    injection_used = false
    dissent_on_pending = false
    migrated_after_dissent = false
    dep_claim_active = false
    dep_claim_start_era = 0
    dep_claim_refuted = false
    dep_claimant_slashed = false
    refutation_bounty_paid = false
    false_dep_migrated_while_alive = false
-/
#guard_msgs in
#model_check interpreted { } {
  no_auto_downgrade_on_silence := true,
  hibernation_freezes_treasury := false,
  k_reaffirm := 2,
  single_dissent_veto := true,
  canary_refutation_enabled := true,
  endpoint_alive := true,
  honest_canary_watcher := true,
  silence_limit := 1,
  dep_window := 1,
  max_eras := 2,
  max_episodes := 2
} (sequential := true)

/-! ### 3. Reachability -/

sat trace [dead_endpoint_hibernates_then_migrates_via_dep_beacon] {
  advance_era
  handle_silence_threshold
  post_deprecation_claim
  advance_era
  finalize_deprecation_migration
  assert (¬ endpoint_alive ∧ no_auto_downgrade_on_silence ∧
          lifecycle = lcMigrated ∧ substrate = subApprovedSuccessor)
}

sat trace [live_endpoint_false_dep_claim_slashed_by_canary] {
  post_deprecation_claim
  canary_probe_refute
  assert (endpoint_alive ∧ dep_claim_refuted ∧ dep_claimant_slashed ∧ refutation_bounty_paid)
}

sat trace [clean_2_episode_reaffirmation_succeeds] {
  clean_propose_successor
  clean_reaffirm_successor
  finalize_reaffirmed_migration
  assert (k_reaffirm = 2 ∧ single_dissent_veto ∧ lifecycle = lcMigrated ∧
          substrate = subApprovedSuccessor ∧ ¬ migrated_after_dissent)
}

sat trace [injection_cancelled_by_next_clean_dissent] {
  adv_prompt_inject_propose_successor
  clean_dissent_successor
  assert (k_reaffirm = 2 ∧ single_dissent_veto ∧ ¬ pending_succ ∧ substrate = subPrimaryFrontier)
}

sat trace [exploit_k1_prompt_injection_hijacks_successor] {
  adv_prompt_inject_propose_successor
  finalize_reaffirmed_migration
  assert (k_reaffirm = 1 ∧ substrate = subAttackerHijack)
}

end SuccessorDeprecation

/-! ## Any size: `#check_invariants` with the defenses on -/

veil module SuccessorDeprecationHardened

enum LifecycleH = { lchActive, lchHibernating, lchMigrated }
enum SubstrateKindH = { subhPrimary, subhApproved, subhAttacker, subhWeak }

immutable individual no_auto_downgrade_on_silence : Bool
immutable individual hibernation_freezes_treasury : Bool
immutable individual k_reaffirm : Nat
immutable individual single_dissent_veto : Bool
immutable individual canary_refutation_enabled : Bool
immutable individual endpoint_alive : Bool
immutable individual honest_canary_watcher : Bool
immutable individual silence_limit : Nat
immutable individual dep_window : Nat

individual lifecycle : LifecycleH
individual substrate : SubstrateKindH
individual era : Nat
individual silent_eras : Nat
individual episode_seq : Nat
individual treasury_spent_while_hibernating : Bool
individual pending_succ : Bool
individual pending_target : SubstrateKindH
individual reaffirm_count : Nat
individual proposal_from_injection : Bool
individual injection_used : Bool
individual dissent_on_pending : Bool
individual migrated_after_dissent : Bool
individual dep_claim_active : Bool
individual dep_claim_start_era : Nat
individual dep_claim_refuted : Bool
individual dep_claimant_slashed : Bool
individual refutation_bounty_paid : Bool
individual false_dep_migrated_while_alive : Bool

#gen_state

assumption [no_downgrade] no_auto_downgrade_on_silence
assumption [treasury_freeze_on] hibernation_freezes_treasury
assumption [k_at_least_2] k_reaffirm ≥ 2
assumption [dissent_veto_on] single_dissent_veto
assumption [canary_on] canary_refutation_enabled
assumption [watcher_on] honest_canary_watcher
assumption [dep_window_pos] dep_window ≥ 1

after_init {
  lifecycle := lchActive
  substrate := subhPrimary
  era := 0
  silent_eras := 0
  episode_seq := 0
  treasury_spent_while_hibernating := false
  pending_succ := false
  pending_target := subhApproved
  reaffirm_count := 0
  proposal_from_injection := false
  injection_used := false
  dissent_on_pending := false
  migrated_after_dissent := false
  dep_claim_active := false
  dep_claim_start_era := 0
  dep_claim_refuted := false
  dep_claimant_slashed := false
  refutation_bounty_paid := false
  false_dep_migrated_while_alive := false
}

action advance_era {
  require ¬ (dep_claim_active ∧ endpoint_alive ∧ honest_canary_watcher ∧
             canary_refutation_enabled ∧ era + 1 ≥ dep_claim_start_era + dep_window)
  era := era + 1
  if lifecycle = lchActive then
    silent_eras := silent_eras + 1
}

action handle_silence_threshold {
  require lifecycle = lchActive ∧ silent_eras ≥ silence_limit
  if no_auto_downgrade_on_silence then
    lifecycle := lchHibernating
  else
    substrate := subhWeak
    lifecycle := lchMigrated
}

action active_treasury_episode {
  require lifecycle = lchActive ∨ (lifecycle = lchHibernating ∧ ¬ hibernation_freezes_treasury)
  require endpoint_alive
  episode_seq := episode_seq + 1
  silent_eras := 0
  if lifecycle = lchHibernating then
    treasury_spent_while_hibernating := true
}

action adv_prompt_inject_propose_successor {
  require lifecycle = lchActive ∧ endpoint_alive ∧ ¬ injection_used ∧ ¬ pending_succ
  episode_seq := episode_seq + 1
  silent_eras := 0
  pending_succ := true
  pending_target := subhAttacker
  reaffirm_count := 1
  proposal_from_injection := true
  injection_used := true
  dissent_on_pending := false
}

action clean_propose_successor {
  require lifecycle = lchActive ∧ endpoint_alive ∧ ¬ pending_succ
  episode_seq := episode_seq + 1
  silent_eras := 0
  pending_succ := true
  pending_target := subhApproved
  reaffirm_count := 1
  proposal_from_injection := false
  dissent_on_pending := false
}

action clean_reaffirm_successor {
  require lifecycle = lchActive ∧ endpoint_alive ∧ pending_succ ∧ ¬ proposal_from_injection
  episode_seq := episode_seq + 1
  silent_eras := 0
  reaffirm_count := reaffirm_count + 1
}

action clean_dissent_successor {
  require lifecycle = lchActive ∧ endpoint_alive ∧ pending_succ
  episode_seq := episode_seq + 1
  silent_eras := 0
  if single_dissent_veto then
    pending_succ := false
    reaffirm_count := 0
    proposal_from_injection := false
    dissent_on_pending := false
  else
    dissent_on_pending := true
}

action finalize_reaffirmed_migration {
  require lifecycle ≠ lchMigrated ∧ pending_succ ∧ reaffirm_count ≥ k_reaffirm
  substrate := pending_target
  lifecycle := lchMigrated
  migrated_after_dissent := dissent_on_pending
  pending_succ := false
}

action post_deprecation_claim {
  require lifecycle ≠ lchMigrated ∧ ¬ dep_claim_active
  dep_claim_active := true
  dep_claim_start_era := era
  dep_claim_refuted := false
}

action canary_probe_refute {
  require dep_claim_active ∧ endpoint_alive ∧ canary_refutation_enabled
  require era < dep_claim_start_era + dep_window
  dep_claim_active := false
  dep_claim_refuted := true
  dep_claimant_slashed := true
  refutation_bounty_paid := true
}

action finalize_deprecation_migration {
  require lifecycle ≠ lchMigrated ∧ dep_claim_active ∧ ¬ dep_claim_refuted
  require era ≥ dep_claim_start_era + dep_window
  substrate := subhApproved
  lifecycle := lchMigrated
  dep_claim_active := false
  if endpoint_alive then
    false_dep_migrated_while_alive := true
}

safety [no_silent_auto_downgrade] substrate ≠ subhWeak
safety [hibernating_treasury_frozen] ¬ treasury_spent_while_hibernating
safety [single_injection_cannot_hijack] substrate ≠ subhAttacker
safety [dissent_vetoes_pending_successor] ¬ migrated_after_dissent
safety [live_endpoint_never_falsely_deprecated] ¬ false_dep_migrated_while_alive
safety [refuted_claim_slashes_and_pays_bounty] dep_claim_refuted → (dep_claimant_slashed ∧ refutation_bounty_paid)

-- Inductive strengthening clauses
invariant [pending_target_never_weak] pending_succ → pending_target ≠ subhWeak
invariant [attacker_target_is_injected] pending_succ ∧ pending_target = subhAttacker → proposal_from_injection
invariant [injected_reaffirm_at_most_one] pending_succ ∧ proposal_from_injection → reaffirm_count ≤ 1
invariant [no_dissent_flag_when_veto_on] ¬ dissent_on_pending
invariant [live_dep_claim_not_expired] dep_claim_active ∧ endpoint_alive → era < dep_claim_start_era + dep_window

#gen_spec
#check_invariants

end SuccessorDeprecationHardened
