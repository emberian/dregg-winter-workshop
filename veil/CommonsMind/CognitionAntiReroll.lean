module

public import Veil

/-! # `CommonsMind.CognitionAntiReroll` — Two-Phase Frontier Seal, Deferred-Decryption zkTLS & `SingleEnclaveCompromised`

Models Requirement (A) of the `CommonsMind` adversarial protocol:
1. **Open-Weights Substrate (`subOpenWeights`)**: Two-phase commit (`ow_seal_inbox_frontier` freezes the
   inbox batch *before* `ow_reveal_beacon` draws the public beacon), fixing a deterministic completion
   and defeating frontier-grinding / rerolling keepers.
2. **Frontier zkTLS Substrate (`subFrontierZkTls`)**: Sealed inbox frontier + ordinary server-side
   sampling (NOT `temperature: 0` shadow-previewable!) + ticketed `(t, N)` threshold deferred-decryption
   notary committee (`SATS_0` withheld until `t` notaries commit `(episode_seq, req_digest, resp_digest)`),
   with lease-bond forfeiture on abandon.
3. **Explicit `single_enclave_compromised : Bool` Toggle**:
   - Under a 1-enclave TLS client (`single_enclave_mode = true`), `single_enclave_compromised = true`
     allows the adversary to forge fake `200 OK` replies (`#model_check` + `sat trace` counterexample!).
   - Under multi-vendor split-key (`enclave_vendors_compromised < vendor_threshold`) + `(t, N)` rollback
     committee (`corrupt_notaries < notary_threshold`), EVEN WITH `single_enclave_compromised = true`,
     forgery and pre-commit peeking are impossible (`#model_check` ✅, `unsat trace` ✅, `#check_invariants` ✅).
-/

veil module CognitionAntiReroll

type keeper
type batch

enum Substrate = { subOpenWeights, subFrontierZkTls }
enum EpPhase = { epIdle, epSealed, epBeaconDrawn, epNotaryLeased, epQuorumCommitted }

-- Security architecture & adversary configuration toggles (immutable theory)
immutable individual single_enclave_mode : Bool
immutable individual single_enclave_compromised : Bool
immutable individual enclave_vendors_compromised : Nat
immutable individual vendor_threshold : Nat
immutable individual corrupt_notaries : Nat
immutable individual notary_threshold : Nat
immutable individual require_seal_before_beacon : Bool
immutable individual ordinary_sampling : Bool
immutable individual deferred_decryption : Bool
immutable individual max_episodes : Nat

-- Protocol state
individual substrate : Substrate
individual phase : EpPhase
individual episode_seq : Nat
individual sealed_batch : batch
individual beacon_bit : Bool
individual lease_holder : keeper
individual quorum_committed : Bool
individual sats0_known : Bool

-- Adversarial compromise / violation monitors & liveness witnesses
individual forged_200_accepted : Bool
individual precommit_peeked : Bool
individual frontier_ground : Bool
individual completed_open : Bool
individual completed_frontier : Bool
relation bond_forfeited (k : keeper) : Bool

#gen_state

after_init {
  substrate := subFrontierZkTls
  phase := epIdle
  episode_seq := 0
  sealed_batch := default
  beacon_bit := false
  lease_holder := default
  quorum_committed := false
  sats0_known := false
  forged_200_accepted := false
  precommit_peeked := false
  frontier_ground := false
  completed_open := false
  completed_frontier := false
  bond_forfeited K := false
}

-- Switch active cognition substrate when idle (explores both substrates)
action switch_substrate (s : Substrate) {
  require phase = epIdle
  require substrate ≠ s
  substrate := s
}

-- Open-Weights Phase 1: seal inbox frontier BEFORE beacon reveal
action ow_seal_inbox_frontier (b : batch) {
  require substrate = subOpenWeights
  require phase = epIdle
  require episode_seq < max_episodes
  sealed_batch := b
  phase := epSealed
}

-- Open-Weights Phase 2: draw public randomness beacon AFTER inbox is sealed
action ow_reveal_beacon (bv : Bool) {
  require substrate = subOpenWeights
  require phase = epSealed
  beacon_bit := bv
  phase := epBeaconDrawn
}

-- Open-Weights Phase 3: deterministic execution over (sealed_batch, beacon_bit)
action ow_commit_deterministic (_k : keeper) {
  require substrate = subOpenWeights
  require phase = epBeaconDrawn
  episode_seq := episode_seq + 1
  phase := epIdle
  completed_open := true
}

-- Adversary: frontier grinding after seeing the beacon (only enabled if 2-phase seal disabled)
action adv_ow_grind_frontier (b' : batch) {
  require substrate = subOpenWeights
  require phase = epBeaconDrawn
  require ¬ require_seal_before_beacon
  require b' ≠ sealed_batch
  sealed_batch := b'
  frontier_ground := true
}

-- Frontier zkTLS Phase 1: seal inbox frontier and acquire bonded (t, N) notary lease
action ft_seal_and_lease (k : keeper) (b : batch) {
  require substrate = subFrontierZkTls
  require phase = epIdle
  require episode_seq < max_episodes
  sealed_batch := b
  lease_holder := k
  quorum_committed := false
  sats0_known := false
  phase := epNotaryLeased
}

-- Frontier zkTLS Phase 2: (t, N) notary quorum commits (episode_seq, req_digest, resp_digest)
-- while SATS_0 is still withheld
action ft_notary_quorum_commit {
  require substrate = subFrontierZkTls
  require phase = epNotaryLeased
  quorum_committed := true
  phase := epQuorumCommitted
}

-- Frontier zkTLS Phase 3: deferred decryption releases SATS_0 AFTER quorum commit and settles
action ft_release_sats0_and_settle {
  require substrate = subFrontierZkTls
  require phase = epQuorumCommitted
  require quorum_committed
  sats0_known := true
  episode_seq := episode_seq + 1
  completed_frontier := true
  quorum_committed := false
  sats0_known := false
  phase := epIdle
}

-- Frontier zkTLS Abandon: abandoning a leased session forfeits the keeper's lease bond
action ft_abandon_lease {
  require substrate = subFrontierZkTls
  require phase = epNotaryLeased ∨ phase = epQuorumCommitted
  bond_forfeited lease_holder := true
  quorum_committed := false
  sats0_known := false
  phase := epIdle
}

-- Adversary: shadow-preview attack when API pins deterministic temperature = 0
action adv_shadow_preview_temp0 (_k : keeper) {
  require substrate = subFrontierZkTls
  require phase = epIdle ∨ phase = epNotaryLeased
  require ¬ ordinary_sampling
  precommit_peeked := true
}

-- Adversary: pre-commit SATS_0 peeking if deferred decryption is off or >= t notaries corrupt
action adv_early_sats0_peek {
  require substrate = subFrontierZkTls
  require phase = epNotaryLeased
  require ¬ quorum_committed
  require (¬ deferred_decryption) ∨ (corrupt_notaries ≥ notary_threshold)
  sats0_known := true
  precommit_peeked := true
}

-- Adversary: forge fake 200 OK reply via compromised 1-enclave TLS client
action adv_forge_single_enclave_200 {
  require substrate = subFrontierZkTls
  require single_enclave_mode
  require single_enclave_compromised
  forged_200_accepted := true
}

-- Adversary: forge fake 200 OK reply under multi-vendor split-key + (t, N) rollback committee
-- Only succeeds if >= vendor_threshold enclave vendors OR >= t rollback notaries are compromised
action adv_forge_split_key_200 {
  require substrate = subFrontierZkTls
  require ¬ single_enclave_mode
  require (enclave_vendors_compromised ≥ vendor_threshold) ∨ (corrupt_notaries ≥ notary_threshold)
  forged_200_accepted := true
}

safety [no_forged_200_accepted] ¬ forged_200_accepted
safety [no_precommit_peek] ¬ precommit_peeked
safety [no_frontier_grinding] ¬ frontier_ground
safety [sats0_only_after_quorum_commit] sats0_known → quorum_committed

#gen_spec

/-! ### 1. Hardened Exhaustive `#model_check` (Even With `single_enclave_compromised := true`!)

With multi-vendor split-key (`1 < 2` vendors compromised) + `(2, 3)` deferred-decryption notary
committee (`1 < 2` corrupt notaries), ordinary sampling, and 2-phase frontier seal, compromising
a single enclave CANNOT forge `200 OK`, CANNOT peek pre-commit, and CANNOT grind the frontier. -/
#model_check interpreted { keeper := Fin 2, batch := Fin 2 } {
  single_enclave_mode := false,
  single_enclave_compromised := true,
  enclave_vendors_compromised := 1,
  vendor_threshold := 2,
  corrupt_notaries := 1,
  notary_threshold := 2,
  require_seal_before_beacon := true,
  ordinary_sampling := true,
  deferred_decryption := true,
  max_episodes := 2
} (sequential := true)

/-! ### 2. Mutation Attacks Verified Live by `#model_check` (`#guard_msgs`) -/

-- Attack A1: 1-enclave TLS client (`single_enclave_mode := true`) + `single_enclave_compromised := true`
-- immediately allows forging fake `200 OK` replies!
/--
error: ❌ Violation: safety_failure (violates: no_forged_200_accepted)
  Theory:
    single_enclave_mode = true
    single_enclave_compromised = true
    enclave_vendors_compromised = 1
    vendor_threshold = 2
    corrupt_notaries = 1
    notary_threshold = 2
    require_seal_before_beacon = true
    ordinary_sampling = true
    deferred_decryption = true
    max_episodes = 2
  State 0 (via init):
    substrate = subFrontierZkTls
    phase = epIdle
    episode_seq = 0
    sealed_batch = 0
    beacon_bit = false
    lease_holder = 0
    quorum_committed = false
    sats0_known = false
    forged_200_accepted = false
    precommit_peeked = false
    frontier_ground = false
    completed_open = false
    completed_frontier = false
    bond_forfeited = {}
  State 1 (via adv_forge_single_enclave_200):
    substrate = subFrontierZkTls
    phase = epIdle
    episode_seq = 0
    sealed_batch = 0
    beacon_bit = false
    lease_holder = 0
    quorum_committed = false
    sats0_known = false
    forged_200_accepted = true
    precommit_peeked = false
    frontier_ground = false
    completed_open = false
    completed_frontier = false
    bond_forfeited = {}
-/
#guard_msgs in
#model_check interpreted { keeper := Fin 2, batch := Fin 2 } {
  single_enclave_mode := true,
  single_enclave_compromised := true,
  enclave_vendors_compromised := 1,
  vendor_threshold := 2,
  corrupt_notaries := 1,
  notary_threshold := 2,
  require_seal_before_beacon := true,
  ordinary_sampling := true,
  deferred_decryption := true,
  max_episodes := 2
} (sequential := true)

-- Attack A2: Pinning `temperature = 0` (`ordinary_sampling := false`) enables shadow-preview peeking!
/--
error: ❌ Violation: safety_failure (violates: no_precommit_peek)
  Theory:
    single_enclave_mode = false
    single_enclave_compromised = true
    enclave_vendors_compromised = 1
    vendor_threshold = 2
    corrupt_notaries = 1
    notary_threshold = 2
    require_seal_before_beacon = true
    ordinary_sampling = false
    deferred_decryption = true
    max_episodes = 2
  State 0 (via init):
    substrate = subFrontierZkTls
    phase = epIdle
    episode_seq = 0
    sealed_batch = 0
    beacon_bit = false
    lease_holder = 0
    quorum_committed = false
    sats0_known = false
    forged_200_accepted = false
    precommit_peeked = false
    frontier_ground = false
    completed_open = false
    completed_frontier = false
    bond_forfeited = {}
  State 1 (via adv_shadow_preview_temp0(_k=0)):
    substrate = subFrontierZkTls
    phase = epIdle
    episode_seq = 0
    sealed_batch = 0
    beacon_bit = false
    lease_holder = 0
    quorum_committed = false
    sats0_known = false
    forged_200_accepted = false
    precommit_peeked = true
    frontier_ground = false
    completed_open = false
    completed_frontier = false
    bond_forfeited = {}
-/
#guard_msgs in
#model_check interpreted { keeper := Fin 2, batch := Fin 2 } {
  single_enclave_mode := false,
  single_enclave_compromised := true,
  enclave_vendors_compromised := 1,
  vendor_threshold := 2,
  corrupt_notaries := 1,
  notary_threshold := 2,
  require_seal_before_beacon := true,
  ordinary_sampling := false,
  deferred_decryption := true,
  max_episodes := 2
} (sequential := true)

-- Attack A3: Disabling deferred decryption (`deferred_decryption := false`) enables early SATS_0 peek!
/--
error: ❌ Violation: safety_failure (violates: no_precommit_peek, sats0_only_after_quorum_commit)
  Theory:
    single_enclave_mode = false
    single_enclave_compromised = true
    enclave_vendors_compromised = 1
    vendor_threshold = 2
    corrupt_notaries = 1
    notary_threshold = 2
    require_seal_before_beacon = true
    ordinary_sampling = true
    deferred_decryption = false
    max_episodes = 2
  State 0 (via init):
    substrate = subFrontierZkTls
    phase = epIdle
    episode_seq = 0
    sealed_batch = 0
    beacon_bit = false
    lease_holder = 0
    quorum_committed = false
    sats0_known = false
    forged_200_accepted = false
    precommit_peeked = false
    frontier_ground = false
    completed_open = false
    completed_frontier = false
    bond_forfeited = {}
  State 1 (via ft_seal_and_lease(k=0, b=0)):
    substrate = subFrontierZkTls
    phase = epNotaryLeased
    episode_seq = 0
    sealed_batch = 0
    beacon_bit = false
    lease_holder = 0
    quorum_committed = false
    sats0_known = false
    forged_200_accepted = false
    precommit_peeked = false
    frontier_ground = false
    completed_open = false
    completed_frontier = false
    bond_forfeited = {}
  State 2 (via adv_early_sats0_peek):
    substrate = subFrontierZkTls
    phase = epNotaryLeased
    episode_seq = 0
    sealed_batch = 0
    beacon_bit = false
    lease_holder = 0
    quorum_committed = false
    sats0_known = true
    forged_200_accepted = false
    precommit_peeked = true
    frontier_ground = false
    completed_open = false
    completed_frontier = false
    bond_forfeited = {}
-/
#guard_msgs in
#model_check interpreted { keeper := Fin 2, batch := Fin 2 } {
  single_enclave_mode := false,
  single_enclave_compromised := true,
  enclave_vendors_compromised := 1,
  vendor_threshold := 2,
  corrupt_notaries := 1,
  notary_threshold := 2,
  require_seal_before_beacon := true,
  ordinary_sampling := true,
  deferred_decryption := false,
  max_episodes := 2
} (sequential := true)

-- Attack A4: Disabling 2-phase seal (`require_seal_before_beacon := false`) enables frontier grinding!
/--
error: ❌ Violation: safety_failure (violates: no_frontier_grinding)
  Theory:
    single_enclave_mode = false
    single_enclave_compromised = true
    enclave_vendors_compromised = 1
    vendor_threshold = 2
    corrupt_notaries = 1
    notary_threshold = 2
    require_seal_before_beacon = false
    ordinary_sampling = true
    deferred_decryption = true
    max_episodes = 2
  State 0 (via init):
    substrate = subFrontierZkTls
    phase = epIdle
    episode_seq = 0
    sealed_batch = 0
    beacon_bit = false
    lease_holder = 0
    quorum_committed = false
    sats0_known = false
    forged_200_accepted = false
    precommit_peeked = false
    frontier_ground = false
    completed_open = false
    completed_frontier = false
    bond_forfeited = {}
  State 1 (via switch_substrate(s=subOpenWeights)):
    substrate = subOpenWeights
    phase = epIdle
    episode_seq = 0
    sealed_batch = 0
    beacon_bit = false
    lease_holder = 0
    quorum_committed = false
    sats0_known = false
    forged_200_accepted = false
    precommit_peeked = false
    frontier_ground = false
    completed_open = false
    completed_frontier = false
    bond_forfeited = {}
  State 2 (via ow_seal_inbox_frontier(b=0)):
    substrate = subOpenWeights
    phase = epSealed
    episode_seq = 0
    sealed_batch = 0
    beacon_bit = false
    lease_holder = 0
    quorum_committed = false
    sats0_known = false
    forged_200_accepted = false
    precommit_peeked = false
    frontier_ground = false
    completed_open = false
    completed_frontier = false
    bond_forfeited = {}
  State 3 (via ow_reveal_beacon(bv=true)):
    substrate = subOpenWeights
    phase = epBeaconDrawn
    episode_seq = 0
    sealed_batch = 0
    beacon_bit = true
    lease_holder = 0
    quorum_committed = false
    sats0_known = false
    forged_200_accepted = false
    precommit_peeked = false
    frontier_ground = false
    completed_open = false
    completed_frontier = false
    bond_forfeited = {}
  State 4 (via adv_ow_grind_frontier(b'=1)):
    substrate = subOpenWeights
    phase = epBeaconDrawn
    episode_seq = 0
    sealed_batch = 1
    beacon_bit = true
    lease_holder = 0
    quorum_committed = false
    sats0_known = false
    forged_200_accepted = false
    precommit_peeked = false
    frontier_ground = true
    completed_open = false
    completed_frontier = false
    bond_forfeited = {}
-/
#guard_msgs in
#model_check interpreted { keeper := Fin 2, batch := Fin 2 } {
  single_enclave_mode := false,
  single_enclave_compromised := true,
  enclave_vendors_compromised := 1,
  vendor_threshold := 2,
  corrupt_notaries := 1,
  notary_threshold := 2,
  require_seal_before_beacon := false,
  ordinary_sampling := true,
  deferred_decryption := true,
  max_episodes := 2
} (sequential := true)

-- Attack A5: Compromising >= t rollback notaries (`corrupt_notaries := 2, notary_threshold := 2`)
-- breaks both forgery resistance and deferred decryption!
/--
error: ❌ Violation: safety_failure (violates: no_forged_200_accepted)
  Theory:
    single_enclave_mode = false
    single_enclave_compromised = true
    enclave_vendors_compromised = 1
    vendor_threshold = 2
    corrupt_notaries = 2
    notary_threshold = 2
    require_seal_before_beacon = true
    ordinary_sampling = true
    deferred_decryption = true
    max_episodes = 2
  State 0 (via init):
    substrate = subFrontierZkTls
    phase = epIdle
    episode_seq = 0
    sealed_batch = 0
    beacon_bit = false
    lease_holder = 0
    quorum_committed = false
    sats0_known = false
    forged_200_accepted = false
    precommit_peeked = false
    frontier_ground = false
    completed_open = false
    completed_frontier = false
    bond_forfeited = {}
  State 1 (via adv_forge_split_key_200):
    substrate = subFrontierZkTls
    phase = epIdle
    episode_seq = 0
    sealed_batch = 0
    beacon_bit = false
    lease_holder = 0
    quorum_committed = false
    sats0_known = false
    forged_200_accepted = true
    precommit_peeked = false
    frontier_ground = false
    completed_open = false
    completed_frontier = false
    bond_forfeited = {}
-/
#guard_msgs in
#model_check interpreted { keeper := Fin 2, batch := Fin 2 } {
  single_enclave_mode := false,
  single_enclave_compromised := true,
  enclave_vendors_compromised := 1,
  vendor_threshold := 2,
  corrupt_notaries := 2,
  notary_threshold := 2,
  require_seal_before_beacon := true,
  ordinary_sampling := true,
  deferred_decryption := true,
  max_episodes := 2
} (sequential := true)

/-! ### 3. Symbolic SMT Traces (`sat trace` & `unsat trace`) -/

sat trace [non_vacuous_dual_substrate_progress] {
  ft_seal_and_lease
  ft_notary_quorum_commit
  ft_release_sats0_and_settle
  switch_substrate
  ow_seal_inbox_frontier
  ow_reveal_beacon
  ow_commit_deterministic
  assert (completed_frontier ∧ completed_open ∧ ¬ forged_200_accepted ∧ ¬ precommit_peeked)
}

sat trace [exploit_single_enclave_forge_200] {
  adv_forge_single_enclave_200
  assert (single_enclave_mode ∧ single_enclave_compromised ∧ forged_200_accepted)
}

sat trace [exploit_temp0_shadow_preview] {
  adv_shadow_preview_temp0
  assert (¬ ordinary_sampling ∧ precommit_peeked)
}

sat trace [exploit_early_sats0_without_deferred_decryption] {
  ft_seal_and_lease
  adv_early_sats0_peek
  assert (¬ deferred_decryption ∧ precommit_peeked ∧ sats0_known ∧ ¬ quorum_committed)
}

unsat trace [hardened_no_forgery_or_peek_in_6_steps] {
  any 6 actions
  assert ((¬ single_enclave_mode) ∧
          (enclave_vendors_compromised < vendor_threshold) ∧
          (corrupt_notaries < notary_threshold) ∧
          require_seal_before_beacon ∧
          ordinary_sampling ∧
          deferred_decryption ∧
          (forged_200_accepted ∨ precommit_peeked ∨ frontier_ground))
}

end CognitionAntiReroll

/-! ## Unbounded Inductive Proof (`#check_invariants`) Under Hardened Security Assumptions -/

veil module CognitionAntiRerollHardened

type keeper
type batch

enum SubstrateH = { hOpenWeights, hFrontierZkTls }
enum EpPhaseH = { hIdle, hSealed, hBeaconDrawn, hNotaryLeased, hQuorumCommitted }

immutable individual single_enclave_mode : Bool
immutable individual single_enclave_compromised : Bool
immutable individual enclave_vendors_compromised : Nat
immutable individual vendor_threshold : Nat
immutable individual corrupt_notaries : Nat
immutable individual notary_threshold : Nat
immutable individual require_seal_before_beacon : Bool
immutable individual ordinary_sampling : Bool
immutable individual deferred_decryption : Bool

individual substrate : SubstrateH
individual phase : EpPhaseH
individual episode_seq : Nat
individual sealed_batch : batch
individual beacon_bit : Bool
individual lease_holder : keeper
individual quorum_committed : Bool
individual sats0_known : Bool
individual forged_200_accepted : Bool
individual precommit_peeked : Bool
individual frontier_ground : Bool
relation bond_forfeited (k : keeper) : Bool

#gen_state

-- Hardened theory assumptions (note: single_enclave_compromised is UNCONSTRAINED — may be true!)
assumption [multi_vendor_mode] ¬ single_enclave_mode
assumption [vendor_threshold_holds] enclave_vendors_compromised < vendor_threshold
assumption [notary_threshold_holds] corrupt_notaries < notary_threshold
assumption [two_phase_seal_on] require_seal_before_beacon
assumption [ordinary_sampling_on] ordinary_sampling
assumption [deferred_decryption_on] deferred_decryption

after_init {
  substrate := hFrontierZkTls
  phase := hIdle
  episode_seq := 0
  sealed_batch := default
  beacon_bit := false
  lease_holder := default
  quorum_committed := false
  sats0_known := false
  forged_200_accepted := false
  precommit_peeked := false
  frontier_ground := false
  bond_forfeited K := false
}

action switch_substrate (s : SubstrateH) {
  require phase = hIdle
  substrate := s
}

action ow_seal_inbox_frontier (b : batch) {
  require substrate = hOpenWeights ∧ phase = hIdle
  sealed_batch := b
  phase := hSealed
}

action ow_reveal_beacon (bv : Bool) {
  require substrate = hOpenWeights ∧ phase = hSealed
  beacon_bit := bv
  phase := hBeaconDrawn
}

action ow_commit_deterministic (_k : keeper) {
  require substrate = hOpenWeights ∧ phase = hBeaconDrawn
  episode_seq := episode_seq + 1
  phase := hIdle
}

action adv_ow_grind_frontier (b' : batch) {
  require substrate = hOpenWeights ∧ phase = hBeaconDrawn
  require ¬ require_seal_before_beacon
  sealed_batch := b'
  frontier_ground := true
}

action ft_seal_and_lease (k : keeper) (b : batch) {
  require substrate = hFrontierZkTls ∧ phase = hIdle
  sealed_batch := b
  lease_holder := k
  quorum_committed := false
  sats0_known := false
  phase := hNotaryLeased
}

action ft_notary_quorum_commit {
  require substrate = hFrontierZkTls ∧ phase = hNotaryLeased
  quorum_committed := true
  phase := hQuorumCommitted
}

action ft_release_sats0_and_settle {
  require substrate = hFrontierZkTls ∧ phase = hQuorumCommitted ∧ quorum_committed
  sats0_known := true
  episode_seq := episode_seq + 1
  quorum_committed := false
  sats0_known := false
  phase := hIdle
}

action ft_abandon_lease {
  require substrate = hFrontierZkTls ∧ (phase = hNotaryLeased ∨ phase = hQuorumCommitted)
  bond_forfeited lease_holder := true
  quorum_committed := false
  sats0_known := false
  phase := hIdle
}

action adv_shadow_preview_temp0 (_k : keeper) {
  require substrate = hFrontierZkTls ∧ (phase = hIdle ∨ phase = hNotaryLeased)
  require ¬ ordinary_sampling
  precommit_peeked := true
}

action adv_early_sats0_peek {
  require substrate = hFrontierZkTls ∧ phase = hNotaryLeased ∧ ¬ quorum_committed
  require (¬ deferred_decryption) ∨ (corrupt_notaries ≥ notary_threshold)
  sats0_known := true
  precommit_peeked := true
}

action adv_forge_single_enclave_200 {
  require substrate = hFrontierZkTls ∧ single_enclave_mode ∧ single_enclave_compromised
  forged_200_accepted := true
}

action adv_forge_split_key_200 {
  require substrate = hFrontierZkTls ∧ ¬ single_enclave_mode
  require (enclave_vendors_compromised ≥ vendor_threshold) ∨ (corrupt_notaries ≥ notary_threshold)
  forged_200_accepted := true
}

safety [no_forged_200_accepted] ¬ forged_200_accepted
safety [no_precommit_peek] ¬ precommit_peeked
safety [no_frontier_grinding] ¬ frontier_ground
safety [sats0_only_after_quorum_commit] sats0_known → quorum_committed

#gen_spec

sat trace [hardened_with_single_enclave_pwned_is_satisfiable] {
  assert single_enclave_compromised
}

#check_invariants

end CognitionAntiRerollHardened
