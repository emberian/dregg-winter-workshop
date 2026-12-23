module

public import Veil
public import CommonsMind.CognitionAntiReroll
public import CommonsMind.HttpFaultBinarySplit
public import CommonsMind.MailGasTreasury
public import CommonsMind.SuccessorDeprecation
public import CommonsMind.SpineRespondOrSlash

/-! # An agent nobody operates: the joint model

A mind whose mail, model access, funds and succession are run by keepers that nobody trusts. This module puts the
five parts below in one transition system, because their failures interact; each part also has its own module with
larger bounds:

- cognition (`CognitionAntiReroll`): which completion becomes the mind's, when a keeper may retry or peek;
- provider errors (`HttpFaultBinarySplit`): who pays for a failed call, and how one unanswerable message is isolated;
- gas (`MailGasTreasury`): senders pay for their mail, the treasury only for wakeups the mind scheduled;
- succession (`SuccessorDeprecation`): hibernation, a change of model, a claim that the provider is gone;
- settlement (`SpineRespondOrSlash`): bonded state tips, challenges and payouts.

`#model_check` explores all states of a small instance (here two keepers, two messages and one nonce). Each defense is
a Boolean of the theory; switching one off gives a violation, whose trace `#guard_msgs` pins. The five part modules
also prove their invariants for every size with `#check_invariants`, from the assumptions stated above it; the joint
model is checked only at that small size.
-/

set_option maxRecDepth 2048

veil module CommonsMind

type keeper
type mail
type nonce

enum CmSubstrate = { cmOpenWeights, cmFrontierZkTls, cmApprovedSuccessor, cmAttackerHijack, cmWeakFallback }
enum CmLifecycle = { cmActive, cmHibernating, cmMigrated }
enum CmPhase = { cmIdle, cmSealed, cmBeaconDrawn, cmLeased, cmQuorumCommitted }
enum CmMailState = { cmQueued, cmExecuted, cmRefusedPoison }
enum CmFaultClass = { cmReceiptFold, cmNullifierGap, cmObjectLaneZk }
enum CmTipState = { cmTipNone, cmTipPending, cmTipChallenged, cmTipFinalized, cmTipSlashed }
enum AdvBreach = {
  brForged200,
  brPrecommitPeek,
  brFrontierGrind,
  brMigratedAfterDissent,
  brFalseDepAlive,
  brPaidUnfinalized,
  brPaidFraudulent,
  brSybilFreeSlash
}

-- Unified security & defense toggles (immutable theory)
immutable function mail_idx : mail → Nat
immutable relation is_poison (m : mail) : Bool
immutable individual single_enclave_mode : Bool
immutable individual single_enclave_compromised : Bool
immutable individual enclave_vendors_compromised : Nat
immutable individual vendor_threshold : Nat
immutable individual corrupt_notaries : Nat
immutable individual notary_threshold : Nat
immutable individual require_seal_before_beacon : Bool
immutable individual ordinary_sampling : Bool
immutable individual deferred_decryption : Bool
immutable individual pin_auth_header_template : Bool
immutable individual binary_split_enabled : Bool
immutable individual poison_quorum_m : Nat
immutable individual mail_pays_own_gas : Bool
immutable individual no_auto_downgrade_on_silence : Bool
immutable individual k_reaffirm : Nat
immutable individual single_dissent_veto : Bool
immutable individual canary_refutation_enabled : Bool
immutable individual endpoint_alive : Bool
immutable individual require_finalized_tip_for_payout : Bool
immutable individual verify_all_fault_classes : Bool
immutable individual anti_sybil_slash_split : Bool
immutable individual extend_deadline_on_defend : Bool
immutable individual initial_treasury : Nat
immutable individual floor_reserve : Nat
immutable individual max_episodes : Nat
immutable individual max_eras : Nat
immutable individual max_slots : Nat

-- Compact 29-field coupled protocol state across all 6 mechanics
individual lifecycle : CmLifecycle
individual substrate : CmSubstrate
individual phase : CmPhase
individual episode_seq : Nat
individual era : Nat
individual slot : Nat
individual batch_lo : Nat
individual batch_hi : Nat
individual lease_holder : keeper
function mail_status : mail → CmMailState
relation obs400 (k : keeper) : Bool
individual obs400_count : Nat
individual cred_faults : Nat
individual forfeited_fees : Nat
individual treasury : Nat
individual treasury_spent : Nat
individual treasury_spent_on_mail : Nat
individual mail_gas_escrow : Nat
individual self_wakeup_pending : Bool
individual pending_succ : Bool
individual pending_injected : Bool
individual reaffirm_count : Nat
individual dissent_ignored : Bool
individual dep_claim_active : Bool
individual dep_claim_era : Nat
individual tip_state : CmTipState
individual tip_deadline : Nat
individual tip_challenged_class : CmFaultClass
individual tip_self_challenged : Bool
individual tip_finalized : Bool
individual tip_finalized_valid : Bool
relation tip_bad (fc : CmFaultClass) : Bool
relation tip_defended (fc : CmFaultClass) : Bool
relation payout_nf (n : nonce) : Bool
relation breached (b : AdvBreach) : Bool

#gen_state

ghost relation in_active_batch (m : mail) :=
  phase ≠ cmIdle ∧ batch_lo ≤ mail_idx m ∧ mail_idx m ≤ batch_hi ∧ mail_status m = cmQueued

ghost relation batch_has_poison :=
  ∃ m, in_active_batch m ∧ is_poison m

ghost relation has_undefended_tip_fault :=
  ∃ fc, tip_bad fc ∧ ¬ tip_defended fc

ghost relation tip_is_fraudulent :=
  ∃ fc, tip_bad fc

procedure init_cognition {
  lifecycle := cmActive
  substrate := cmFrontierZkTls
  phase := cmIdle
  episode_seq := 0
  era := 0
  slot := 0
  batch_lo := 0
  batch_hi := 0
  lease_holder := default
  mail_status M := cmQueued
  obs400 K := false
  obs400_count := 0
}

procedure init_accounting_and_gov {
  cred_faults := 0
  forfeited_fees := 0
  treasury := initial_treasury
  treasury_spent := 0
  treasury_spent_on_mail := 0
  mail_gas_escrow := 2
  self_wakeup_pending := true
  pending_succ := false
  pending_injected := false
  reaffirm_count := 0
  dissent_ignored := false
  dep_claim_active := false
  dep_claim_era := 0
}

procedure init_spine_and_monitors {
  tip_state := cmTipNone
  tip_deadline := 0
  tip_challenged_class := cmReceiptFold
  tip_self_challenged := false
  tip_finalized := false
  tip_finalized_valid := true
  tip_bad FC := false
  tip_defended FC := false
  payout_nf N := false
  breached B := false
}

after_init {
  init_cognition
  init_accounting_and_gov
  init_spine_and_monitors
}

-- (A/B) Two-phase frontier seal BEFORE beacon or notary lease
action seal_inbox_frontier (lo_m hi_m : mail) {
  require lifecycle = cmActive ∧ phase = cmIdle ∧ episode_seq < max_episodes
  require mail_status lo_m = cmQueued ∧ mail_status hi_m = cmQueued
  require ∀ m, mail_status m = cmQueued → mail_idx lo_m ≤ mail_idx m
  require ∀ m, mail_status m = cmQueued → mail_idx m ≤ mail_idx hi_m
  batch_lo := mail_idx lo_m
  batch_hi := mail_idx hi_m
  obs400 K := false
  obs400_count := 0
  phase := cmSealed
}

action ow_reveal_beacon {
  require lifecycle = cmActive ∧ substrate = cmOpenWeights ∧ phase = cmSealed
  phase := cmBeaconDrawn
}

action adv_ow_grind_frontier (m' : mail) {
  require phase = cmBeaconDrawn ∧ ¬ require_seal_before_beacon
  require mail_idx m' ≠ batch_lo ∧ mail_idx m' ≤ batch_hi
  batch_lo := mail_idx m'
  breached brFrontierGrind := true
}

action ft_acquire_lease (k : keeper) {
  require lifecycle = cmActive ∧ substrate = cmFrontierZkTls ∧ phase = cmSealed
  require ¬ obs400 k ∧ obs400_count < poison_quorum_m
  lease_holder := k
  phase := cmLeased
}

-- (B) 3-way HTTP fault split: 401/403/429 (slash & unconsumed), 5xx (zero penalty & unconsumed),
--     400/413/422 (pinned auth header + m-keeper quorum + binary split)
action http_401_403_429_cred_fault {
  require phase = cmLeased ∧ cred_faults < 1
  phase := cmSealed
  cred_faults := cred_faults + 1
  forfeited_fees := forfeited_fees + 1
}

action http_5xx_provider_fault {
  require phase = cmLeased
  phase := cmSealed
}

action http_400_prompt_reject {
  require phase = cmLeased ∧ batch_has_poison
  if ¬ obs400 lease_holder then
    obs400 lease_holder := true
    obs400_count := obs400_count + 1
  phase := cmSealed
}

action adv_sybil_malformed_400 {
  require phase = cmLeased ∧ ¬ pin_auth_header_template ∧ ¬ batch_has_poison
  if ¬ obs400 lease_holder then
    obs400 lease_holder := true
    obs400_count := obs400_count + 1
  phase := cmSealed
}

action resolve_400_quorum {
  require phase = cmSealed ∧ obs400_count ≥ poison_quorum_m
  if batch_lo < batch_hi ∧ binary_split_enabled then
    batch_hi := (batch_lo + batch_hi) / 2
    obs400 K := false
    obs400_count := 0
  else
    mail_status M :=
      if batch_lo ≤ mail_idx M ∧ mail_idx M ≤ batch_hi ∧ mail_status M = cmQueued
      then cmRefusedPoison
      else mail_status M
    obs400 K := false
    obs400_count := 0
    phase := cmIdle
}

action ft_notary_quorum_commit {
  require phase = cmLeased ∧ ¬ batch_has_poison
  phase := cmQuorumCommitted
}

-- (A/B/C) Settle external-mail episode (mail pays its own gas from mail_gas_escrow)
action settle_mail_episode {
  require lifecycle = cmActive
  require (substrate = cmFrontierZkTls ∧ phase = cmQuorumCommitted) ∨
          (substrate = cmOpenWeights ∧ phase = cmBeaconDrawn ∧ ¬ batch_has_poison)
  if mail_pays_own_gas then
    require mail_gas_escrow ≥ 1
    mail_gas_escrow := mail_gas_escrow - 1
  else
    require treasury ≥ 1
    treasury := treasury - 1
    treasury_spent := treasury_spent + 1
    treasury_spent_on_mail := treasury_spent_on_mail + 1
  mail_status M :=
    if batch_lo ≤ mail_idx M ∧ mail_idx M ≤ batch_hi ∧ mail_status M = cmQueued
    then cmExecuted
    else mail_status M
  episode_seq := episode_seq + 1
  obs400 K := false
  obs400_count := 0
  phase := cmIdle
}

-- (C) SelfScheduledWakeup: only path allowed to spend keyless treasury (preserves floor_reserve)
action settle_self_wakeup_episode (schedule_next : Bool) {
  require lifecycle = cmActive ∧ phase = cmIdle ∧ self_wakeup_pending ∧ episode_seq < max_episodes
  require treasury ≥ floor_reserve + 1
  treasury := treasury - 1
  treasury_spent := treasury_spent + 1
  self_wakeup_pending := schedule_next
  episode_seq := episode_seq + 1
}

-- (A) Adversary enclave / notary / temp=0 attacks
action adv_forge_200 {
  require substrate = cmFrontierZkTls
  require (single_enclave_mode ∧ single_enclave_compromised) ∨
          (¬ single_enclave_mode ∧ (enclave_vendors_compromised ≥ vendor_threshold ∨
                                    corrupt_notaries ≥ notary_threshold))
  breached brForged200 := true
}

action adv_precommit_peek {
  require substrate = cmFrontierZkTls
  require (¬ ordinary_sampling) ∨
          (phase = cmLeased ∧ ((¬ deferred_decryption) ∨ corrupt_notaries ≥ notary_threshold))
  breached brPrecommitPeek := true
}

-- (D) Hibernation on silence + K-episode successor reaffirmation with single-dissent veto + deprecation beacon
action advance_era {
  require era < max_eras
  require ¬ (dep_claim_active ∧ endpoint_alive ∧ canary_refutation_enabled ∧ era + 1 ≥ dep_claim_era + 1)
  era := era + 1
}

action handle_silence_hibernation {
  require lifecycle = cmActive ∧ era ≥ 1 ∧ phase = cmIdle
  if no_auto_downgrade_on_silence then
    lifecycle := cmHibernating
  else
    substrate := cmWeakFallback
    lifecycle := cmMigrated
}

action adv_prompt_inject_successor {
  require lifecycle = cmActive ∧ endpoint_alive ∧ phase = cmIdle ∧ ¬ pending_succ ∧ episode_seq < max_episodes
  episode_seq := episode_seq + 1
  pending_succ := true
  pending_injected := true
  reaffirm_count := 1
  dissent_ignored := false
}

action clean_dissent_successor {
  require lifecycle = cmActive ∧ endpoint_alive ∧ phase = cmIdle ∧ pending_succ ∧ episode_seq < max_episodes
  episode_seq := episode_seq + 1
  if single_dissent_veto then
    pending_succ := false
    pending_injected := false
    reaffirm_count := 0
    dissent_ignored := false
  else
    dissent_ignored := true
}

action finalize_reaffirmed_migration {
  require lifecycle ≠ cmMigrated ∧ pending_succ ∧ reaffirm_count ≥ k_reaffirm
  if pending_injected then
    substrate := cmAttackerHijack
  else
    substrate := cmApprovedSuccessor
  if dissent_ignored then
    breached brMigratedAfterDissent := true
  lifecycle := cmMigrated
  pending_succ := false
}

action post_deprecation_claim {
  require lifecycle ≠ cmMigrated ∧ ¬ dep_claim_active
  dep_claim_active := true
  dep_claim_era := era
}

action canary_probe_refute {
  require dep_claim_active ∧ endpoint_alive ∧ canary_refutation_enabled ∧ era < dep_claim_era + 1
  dep_claim_active := false
}

action finalize_deprecation_migration {
  require lifecycle ≠ cmMigrated ∧ dep_claim_active ∧ era ≥ dep_claim_era + 1
  substrate := cmApprovedSuccessor
  lifecycle := cmMigrated
  dep_claim_active := false
  if endpoint_alive then
    breached brFalseDepAlive := true
}

-- (E) Three-class Sheetpan SpineTip Respond-or-Slash + keyless ZkSpineVault settlement
action assert_spine_tip (bad_rf bad_ng bad_oz : Bool) {
  require (tip_state = cmTipNone ∨ tip_state = cmTipSlashed) ∧ ¬ tip_finalized
  tip_state := cmTipPending
  tip_deadline := slot + 1
  tip_bad FC :=
    (FC = cmReceiptFold ∧ bad_rf) ∨
    (FC = cmNullifierGap ∧ bad_ng) ∨
    (FC = cmObjectLaneZk ∧ bad_oz)
  tip_defended FC := false
}

action challenge_spine_tip (fc : CmFaultClass) (is_self : Bool) {
  require tip_state = cmTipPending ∧ slot < tip_deadline ∧ ¬ tip_defended fc
  tip_state := cmTipChallenged
  tip_challenged_class := fc
  tip_self_challenged := is_self
}

action respond_spine_tip {
  require tip_state = cmTipChallenged
  require (¬ tip_bad tip_challenged_class) ∨ (¬ verify_all_fault_classes)
  tip_defended tip_challenged_class := true
  if extend_deadline_on_defend then
    tip_deadline := slot + 1
  tip_state := cmTipPending
}

action slash_unanswered_spine_tip {
  require tip_state = cmTipChallenged
  tip_state := cmTipSlashed
  if ¬ anti_sybil_slash_split ∧ tip_self_challenged then
    breached brSybilFreeSlash := true
}

action advance_slot {
  require slot < max_slots
  require ¬ (tip_state = cmTipPending ∧ has_undefended_tip_fault ∧ slot + 1 ≥ tip_deadline)
  slot := slot + 1
}

action finalize_spine_tip {
  require tip_state = cmTipPending ∧ slot ≥ tip_deadline
  tip_state := cmTipFinalized
  tip_finalized := true
  if tip_is_fraudulent then
    tip_finalized_valid := false
  else
    tip_finalized_valid := true
}

action claim_zk_spine_outbox (n : nonce) {
  require ¬ payout_nf n
  if require_finalized_tip_for_payout then
    require tip_finalized
  else
    require tip_finalized ∨ tip_state = cmTipPending
  payout_nf n := true
  if ¬ tip_finalized then
    breached brPaidUnfinalized := true
  if tip_finalized ∧ ¬ tip_finalized_valid then
    breached brPaidFraudulent := true
}

-- Master Unified Safety Properties covering ALL 6 protocol mechanics.
safety [no_forged_200_accepted] ¬ breached brForged200
safety [no_precommit_peek] ¬ breached brPrecommitPeek
safety [no_frontier_grinding] ¬ breached brFrontierGrind
safety [no_honest_mail_censored] ∀ m, mail_status m = cmRefusedPoison → is_poison m
safety [no_poison_mail_executed] ∀ m, mail_status m = cmExecuted → ¬ is_poison m
safety [cred_fault_slashes_5xx_zero_penalty] forfeited_fees = cred_faults
safety [mail_pump_zero_treasury_drain] treasury_spent_on_mail = 0
safety [treasury_conserved] treasury + treasury_spent = initial_treasury
safety [floor_reserve_intact] floor_reserve ≤ treasury
safety [no_silent_auto_downgrade] substrate ≠ cmWeakFallback
safety [single_injection_cannot_hijack] substrate ≠ cmAttackerHijack
safety [dissent_vetoes_pending_successor] ¬ breached brMigratedAfterDissent
safety [live_endpoint_never_falsely_deprecated] ¬ breached brFalseDepAlive
safety [no_payout_from_unfinalized_tip] ¬ breached brPaidUnfinalized
safety [no_payout_from_fraudulent_tip] ¬ breached brPaidFraudulent
safety [anti_sybil_self_slash_loss] ¬ breached brSybilFreeSlash

#gen_spec

/-! ### Unified Coupled Exhaustive `#model_check` (Compiled Native Binary)

Exhaustively checks ALL 6 protocol mechanics simultaneously with `single_enclave_compromised := true`
under multi-vendor split-key (`1 < 2`) + `(2, 3)` deferred-decryption rollback committee. -/
#model_check { keeper := Fin 2, mail := Fin 2, nonce := Fin 1 } {
  mail_idx := fun m => m.val,
  is_poison := fun m => m.val == 1,
  single_enclave_mode := false,
  single_enclave_compromised := true,
  enclave_vendors_compromised := 1,
  vendor_threshold := 2,
  corrupt_notaries := 1,
  notary_threshold := 2,
  require_seal_before_beacon := true,
  ordinary_sampling := true,
  deferred_decryption := true,
  pin_auth_header_template := true,
  binary_split_enabled := true,
  poison_quorum_m := 2,
  mail_pays_own_gas := true,
  no_auto_downgrade_on_silence := true,
  k_reaffirm := 2,
  single_dissent_veto := true,
  canary_refutation_enabled := true,
  endpoint_alive := true,
  require_finalized_tip_for_payout := true,
  verify_all_fault_classes := true,
  anti_sybil_slash_split := true,
  extend_deadline_on_defend := true,
  initial_treasury := 3,
  floor_reserve := 1,
  max_episodes := 1,
  max_eras := 1,
  max_slots := 1
}

-- Unified Toggle Attack: flipping `single_enclave_mode := true` with `single_enclave_compromised := true`
-- immediately breaks `no_forged_200_accepted` in the full coupled protocol.
/--
error: ❌ Violation: safety_failure (violates: no_forged_200_accepted)
  Theory:
    mail_idx = {0 ↦ 0, 1 ↦ 1}
    is_poison = {1}
    single_enclave_mode = true
    single_enclave_compromised = true
    enclave_vendors_compromised = 1
    vendor_threshold = 2
    corrupt_notaries = 1
    notary_threshold = 2
    require_seal_before_beacon = true
    ordinary_sampling = true
    deferred_decryption = true
    pin_auth_header_template = true
    binary_split_enabled = true
    poison_quorum_m = 2
    mail_pays_own_gas = true
    no_auto_downgrade_on_silence = true
    k_reaffirm = 2
    single_dissent_veto = true
    canary_refutation_enabled = true
    endpoint_alive = true
    require_finalized_tip_for_payout = true
    verify_all_fault_classes = true
    anti_sybil_slash_split = true
    extend_deadline_on_defend = true
    initial_treasury = 3
    floor_reserve = 1
    max_episodes = 1
    max_eras = 1
    max_slots = 1
  State 0 (via init):
    lifecycle = cmActive
    substrate = cmFrontierZkTls
    phase = cmIdle
    episode_seq = 0
    era = 0
    slot = 0
    batch_lo = 0
    batch_hi = 0
    lease_holder = 0
    mail_status = {0 ↦ cmQueued, 1 ↦ cmQueued}
    obs400 = {}
    obs400_count = 0
    cred_faults = 0
    forfeited_fees = 0
    treasury = 3
    treasury_spent = 0
    treasury_spent_on_mail = 0
    mail_gas_escrow = 2
    self_wakeup_pending = true
    pending_succ = false
    pending_injected = false
    reaffirm_count = 0
    dissent_ignored = false
    dep_claim_active = false
    dep_claim_era = 0
    tip_state = cmTipNone
    tip_deadline = 0
    tip_challenged_class = cmReceiptFold
    tip_self_challenged = false
    tip_finalized = false
    tip_finalized_valid = true
    tip_bad = {}
    tip_defended = {}
    payout_nf = {}
    breached = {}
  State 1 (via adv_forge_200):
    lifecycle = cmActive
    substrate = cmFrontierZkTls
    phase = cmIdle
    episode_seq = 0
    era = 0
    slot = 0
    batch_lo = 0
    batch_hi = 0
    lease_holder = 0
    mail_status = {0 ↦ cmQueued, 1 ↦ cmQueued}
    obs400 = {}
    obs400_count = 0
    cred_faults = 0
    forfeited_fees = 0
    treasury = 3
    treasury_spent = 0
    treasury_spent_on_mail = 0
    mail_gas_escrow = 2
    self_wakeup_pending = true
    pending_succ = false
    pending_injected = false
    reaffirm_count = 0
    dissent_ignored = false
    dep_claim_active = false
    dep_claim_era = 0
    tip_state = cmTipNone
    tip_deadline = 0
    tip_challenged_class = cmReceiptFold
    tip_self_challenged = false
    tip_finalized = false
    tip_finalized_valid = true
    tip_bad = {}
    tip_defended = {}
    payout_nf = {}
    breached = {brForged200}
-/
#guard_msgs in
#model_check interpreted { keeper := Fin 2, mail := Fin 2, nonce := Fin 1 } {
  mail_idx := fun m => m.val,
  is_poison := fun m => m.val == 1,
  single_enclave_mode := true,
  single_enclave_compromised := true,
  enclave_vendors_compromised := 1,
  vendor_threshold := 2,
  corrupt_notaries := 1,
  notary_threshold := 2,
  require_seal_before_beacon := true,
  ordinary_sampling := true,
  deferred_decryption := true,
  pin_auth_header_template := true,
  binary_split_enabled := true,
  poison_quorum_m := 2,
  mail_pays_own_gas := true,
  no_auto_downgrade_on_silence := true,
  k_reaffirm := 2,
  single_dissent_veto := true,
  canary_refutation_enabled := true,
  endpoint_alive := true,
  require_finalized_tip_for_payout := true,
  verify_all_fault_classes := true,
  anti_sybil_slash_split := true,
  extend_deadline_on_defend := true,
  initial_treasury := 3,
  floor_reserve := 1,
  max_episodes := 1,
  max_eras := 1,
  max_slots := 1
}

-- Coupled symbolic SMT reachability & exploit witnesses (unbounded domains)
sat trace [coupled_frontier_mail_zero_treasury_drain] {
  seal_inbox_frontier
  ft_acquire_lease
  ft_notary_quorum_commit
  settle_mail_episode
  assert (mail_pays_own_gas ∧ treasury_spent_on_mail = 0 ∧
          (∃ m, mail_status m = cmExecuted ∧ ¬ is_poison m))
}

sat trace [coupled_spine_tip_and_keyless_outbox_payout] {
  assert_spine_tip
  advance_slot
  finalize_spine_tip
  claim_zk_spine_outbox
  assert (require_finalized_tip_for_payout ∧ tip_finalized ∧ tip_finalized_valid ∧
          ¬ breached brPaidUnfinalized ∧ ¬ breached brPaidFraudulent)
}

sat trace [coupled_single_enclave_compromise_forges_200] {
  adv_forge_200
  assert (single_enclave_mode ∧ single_enclave_compromised ∧ breached brForged200)
}

unsat trace [coupled_hardened_single_enclave_pwned_cannot_forge] {
  adv_forge_200
  assert ((¬ single_enclave_mode) ∧
          single_enclave_compromised ∧
          (enclave_vendors_compromised < vendor_threshold) ∧
          (corrupt_notaries < notary_threshold) ∧
          breached brForged200)
}

unsat trace [coupled_hardened_mail_episode_zero_treasury_drain] {
  seal_inbox_frontier
  ft_acquire_lease
  ft_notary_quorum_commit
  settle_mail_episode
  assert (mail_pays_own_gas ∧ treasury_spent_on_mail > 0)
}

unsat trace [coupled_hardened_unfinalized_payout_impossible] {
  assert_spine_tip
  claim_zk_spine_outbox
  assert (require_finalized_tip_for_payout ∧ breached brPaidUnfinalized)
}

end CommonsMind
