import PanZk.Bushel.VatProofs.CarrierInstances

/-! Full multi-phase `CommonsMind` simulation into the locked ideal vat semantics. -/

namespace PanZk.Bushel.VatProofs.CommonsMindSimulation

open Dsig
open PanZk.Bushel
open PanZk.Bushel.PrefixUmem
open PanZk.Bushel.IdealVat
open PanZk.Bushel.CommonsMindModel
open PanZk.Bushel.RefinementContract
open PanZk.Bushel.VatProofs

set_option autoImplicit false

/-! ## Three-way HTTP fault split -/

/-- The three provider outcomes classified by the protocol. -/
inductive HttpFault where
  | credential
  | transient
  | promptRejected
  deriving DecidableEq, Repr

inductive BatchResolution where
  | executed (lo hi : Nat)
  | quarantined (mail : Nat)
  deriving DecidableEq, Repr

structure BatchState where
  active : Bool
  lo : Nat
  hi : Nat
  quorum : Nat
  leaseHolder : Option Nat
  obs400 : List Nat
  forfeitedFeeCount : Nat
  credFaultCount : Nat
  transient5xxCount : Nat
  resolution : Option BatchResolution
  deriving DecidableEq, Repr

def BatchState.init (lo hi quorum : Nat) : BatchState :=
  ⟨true, lo, hi, quorum, none, [], 0, 0, 0, none⟩

inductive BatchAction where
  | acquireLease (keeper : Nat)
  | reportFault (keeper : Nat) (fault : HttpFault)
  | execute200 (keeper : Nat)
  | resolve400Quorum
  deriving DecidableEq, Repr

/-- Executable counterpart of `SealedInboxBatch`: a rejected prompt records a distinct keeper;
credential faults forfeit exactly one lease fee; transient faults have zero penalty. -/
def batchStep (s : BatchState) : BatchAction → StepOutcome Nat BatchState
  | .acquireLease k =>
    if !s.active || s.leaseHolder.isSome || s.obs400.contains k || s.quorum ≤ s.obs400.length then
      .refused 1
    else
      .accepted { s with leaseHolder := some k }
  | .reportFault k fault =>
    if s.leaseHolder != some k then
      .refused 2
    else
      match fault with
      | .credential =>
        .accepted { s with
          leaseHolder := none
          forfeitedFeeCount := s.forfeitedFeeCount + 1
          credFaultCount := s.credFaultCount + 1 }
      | .transient =>
        .accepted { s with leaseHolder := none, transient5xxCount := s.transient5xxCount + 1 }
      | .promptRejected =>
        .accepted { s with
          leaseHolder := none
          obs400 := if s.obs400.contains k then s.obs400 else k :: s.obs400 }
  | .execute200 k =>
    if s.leaseHolder != some k then
      .refused 3
    else
      .accepted { s with
        active := false
        leaseHolder := none
        obs400 := []
        resolution := some (.executed s.lo s.hi) }
  | .resolve400Quorum =>
    if !s.active || s.leaseHolder.isSome || s.obs400.length < s.quorum then
      .refused 4
    else if s.lo < s.hi then
      .accepted { s with hi := s.lo + (s.hi - s.lo) / 2, obs400 := [] }
    else
      .accepted { s with
        active := false
        obs400 := []
        resolution := some (.quarantined s.lo) }

/-- A total batch-step convenience for executable fault traces. -/
def batchNext (s : BatchState) (a : BatchAction) : BatchState :=
  match batchStep s a with
  | .accepted s' => s'
  | .refused _ => s

/-- The exact three-way fault accounting after a live lease. -/
theorem batch_three_way_fault_split (s : BatchState) (k : Nat)
    (hLease : s.leaseHolder = some k) :
    (∀ s', batchStep s (.reportFault k .credential) = .accepted s' →
      s'.leaseHolder = none ∧ s'.forfeitedFeeCount = s.forfeitedFeeCount + 1 ∧
      s'.credFaultCount = s.credFaultCount + 1 ∧
      s'.transient5xxCount = s.transient5xxCount ∧ s'.active = s.active) ∧
    (∀ s', batchStep s (.reportFault k .transient) = .accepted s' →
      s'.leaseHolder = none ∧ s'.forfeitedFeeCount = s.forfeitedFeeCount ∧
      s'.credFaultCount = s.credFaultCount ∧
      s'.transient5xxCount = s.transient5xxCount + 1 ∧ s'.active = s.active) ∧
    (∀ s', batchStep s (.reportFault k .promptRejected) = .accepted s' →
      s'.leaseHolder = none ∧ k ∈ s'.obs400 ∧
      s'.forfeitedFeeCount = s.forfeitedFeeCount ∧ s'.active = s.active) := by
  have h : (s.leaseHolder != some k) = false := by simp [hLease]
  refine ⟨?_, ?_, ?_⟩ <;>
    intro s' hs <;>
    simp only [batchStep, h, Bool.false_eq_true, ↓reduceIte, StepOutcome.accepted.injEq] at hs <;>
    subst s' <;> simp
  by_cases hk : k ∈ s.obs400 <;> simp [hk]

/-! ## Hibernation, K-episode reaffirmation, and canary deprecation -/

inductive Lifecycle where
  | active
  | hibernating
  | migrated
  deriving DecidableEq, Repr

inductive SuccessorTarget where
  | primaryFrontier
  | approvedSuccessor
  | attackerHijack
  | weakFallback
  deriving DecidableEq, Repr

structure SuccessorProposal where
  target : SuccessorTarget
  reaffirmCount : Nat
  lastReaffirmEpisode : Nat
  injected : Bool
  deriving DecidableEq, Repr

structure SuccessorState where
  lifecycle : Lifecycle
  substrate : SuccessorTarget
  era : Nat
  silentEras : Nat
  episodeSeq : Nat
  pending : Option SuccessorProposal
  dissentOnPending : Bool
  migratedAfterDissent : Bool
  depClaimStart : Option Nat
  depClaimRefuted : Bool
  depClaimantSlashed : Bool
  refutationBountyPaid : Bool
  falseDeprecationMigration : Bool
  deriving DecidableEq, Repr

def SuccessorState.init : SuccessorState :=
  ⟨.active, .primaryFrontier, 0, 0, 0, none, false, false, none, false, false, false, false⟩

inductive SuccessorAction where
  | advanceEra (endpointAlive honestCanaryWatcher : Bool) (window : Nat)
  | hibernate (silenceLimit : Nat)
  | propose (target : SuccessorTarget) (injected : Bool)
  | reaffirm
  | dissent
  | finalizeReaffirmed (k : Nat)
  | postDeprecationClaim
  | canaryRefute (endpointAlive : Bool) (window : Nat)
  | finalizeDeprecation (endpointAlive : Bool) (window : Nat)
  deriving DecidableEq, Repr

/-- Hardened successor rules: silence hibernates without changing substrate; dissent cancels a
proposal; injected proposals cannot be reaffirmed; and a live canary refutes inside the window. -/
def successorStep (s : SuccessorState) : SuccessorAction → StepOutcome Nat SuccessorState
  | .advanceEra endpointAlive watcher window =>
    let liveExpires :=
      match s.depClaimStart with
      | some start => endpointAlive && watcher && decide (start + window ≤ s.era + 1)
      | none => false
    if liveExpires then
      .refused 10
    else
      .accepted { s with
        era := s.era + 1
        silentEras := if s.lifecycle == .active then s.silentEras + 1 else s.silentEras }
  | .hibernate limit =>
    if s.lifecycle != .active || s.silentEras < limit then
      .refused 11
    else
      .accepted { s with lifecycle := .hibernating }
  | .propose target injected =>
    if s.lifecycle != .active || s.pending.isSome then
      .refused 12
    else
      .accepted { s with
        episodeSeq := s.episodeSeq + 1
        silentEras := 0
        pending := some ⟨target, 1, s.episodeSeq + 1, injected⟩ }
  | .reaffirm =>
    match s.pending with
    | none => .refused 13
    | some p =>
      if s.lifecycle != .active || p.injected || s.episodeSeq + 1 ≤ p.lastReaffirmEpisode then
        .refused 14
      else
        .accepted { s with
          episodeSeq := s.episodeSeq + 1
          silentEras := 0
          pending := some { p with
            reaffirmCount := p.reaffirmCount + 1
            lastReaffirmEpisode := s.episodeSeq + 1 } }
  | .dissent =>
    match s.pending with
    | none => .refused 15
    | some p =>
      if s.lifecycle != .active || s.episodeSeq + 1 ≤ p.lastReaffirmEpisode then
        .refused 16
      else
        .accepted { s with
          episodeSeq := s.episodeSeq + 1
          silentEras := 0
          pending := none
          dissentOnPending := false }
  | .finalizeReaffirmed k =>
    match s.pending with
    | none => .refused 17
    | some p =>
      if s.lifecycle == .migrated || p.reaffirmCount < k || s.dissentOnPending then
        .refused 18
      else
        .accepted { s with
          lifecycle := .migrated
          substrate := p.target
          pending := none
          migratedAfterDissent := false }
  | .postDeprecationClaim =>
    if s.lifecycle == .migrated || s.depClaimStart.isSome then
      .refused 19
    else
      .accepted { s with depClaimStart := some s.era, depClaimRefuted := false }
  | .canaryRefute endpointAlive window =>
    match s.depClaimStart with
    | none => .refused 20
    | some start =>
      if !endpointAlive || start + window ≤ s.era then
        .refused 21
      else
        .accepted { s with
          depClaimStart := none
          depClaimRefuted := true
          depClaimantSlashed := true
          refutationBountyPaid := true }
  | .finalizeDeprecation endpointAlive window =>
    match s.depClaimStart with
    | none => .refused 22
    | some start =>
      if s.lifecycle == .migrated || s.depClaimRefuted || s.era < start + window then
        .refused 23
      else
        .accepted { s with
          lifecycle := .migrated
          substrate := .approvedSuccessor
          depClaimStart := none
          falseDeprecationMigration := endpointAlive }

/-- A total source-step convenience for executable traces. -/
def successorNext (s : SuccessorState) (a : SuccessorAction) : SuccessorState :=
  match successorStep s a with
  | .accepted s' => s'
  | .refused _ => s

/-- One clean dissent cancels the whole pending successor, including an injected one. -/
theorem successor_dissent_veto (s : SuccessorState) (p : SuccessorProposal)
    (hp : s.pending = some p) (hl : s.lifecycle = .active)
    (hep : p.lastReaffirmEpisode < s.episodeSeq + 1) :
    ∃ s', successorStep s .dissent = .accepted s' ∧
      s'.pending = none ∧ s'.substrate = s.substrate := by
  have hle : ¬ s.episodeSeq + 1 ≤ p.lastReaffirmEpisode := by omega
  have hlife : (s.lifecycle != .active) = false := by simp [hl]
  let next : SuccessorState :=
    { s with
      episodeSeq := s.episodeSeq + 1
      silentEras := 0
      pending := none
      dissentOnPending := false }
  refine ⟨next, ?_, rfl, rfl⟩
  simp [successorStep, hp, hlife, hle, next]

/-- An unleased live canary response slashes the claimant and pays the refuter. -/
theorem successor_canary_refutes (s : SuccessorState) (start window : Nat)
    (hp : s.depClaimStart = some start) (hearly : s.era < start + window) :
    ∃ s', successorStep s (.canaryRefute true window) = .accepted s' ∧
      s'.depClaimantSlashed = true ∧ s'.refutationBountyPaid = true ∧
      s'.depClaimStart = none := by
  have hle : ¬ start + window ≤ s.era := by omega
  let next : SuccessorState :=
    { s with
      depClaimStart := none
      depClaimRefuted := true
      depClaimantSlashed := true
      refutationBountyPaid := true }
  refine ⟨next, ?_, rfl, rfl, rfl⟩
  simp [successorStep, hp, hearly, hle, next]

/-! ## Unified source machine -/

structure MindState where
  core : CMState
  batch : BatchState
  successor : SuccessorState
  deriving DecidableEq, Repr

inductive MindAction where
  | cognition (act : CMAction)
  | batch (act : BatchAction)
  | successor (act : SuccessorAction)
  deriving DecidableEq, Repr

/-- The full source transition: locked cognition, the three-way batch fault split, and the
successor/deprecation state machine. -/
def mindStep (P : CMParams) (s : MindState) : MindAction → StepOutcome Nat MindState
  | .cognition act =>
    match cmStep P s.core act with
    | .accepted core => .accepted { s with core := core }
    | .refused _ => .refused 30
  | .batch act =>
    match batchStep s.batch act with
    | .accepted batch => .accepted { s with batch := batch }
    | .refused _ => .refused 31
  | .successor act =>
    match successorStep s.successor act with
    | .accepted successor => .accepted { s with successor := successor }
    | .refused _ => .refused 32

/-- Every accepted source transition either preserves the inbox or joins a newly posted bit. -/
theorem mindStep_inbox_join (P : CMParams) (s s' : MindState) (a : MindAction)
    (h : mindStep P s a = .accepted s') :
    s.core.inboxMask ||| s'.core.inboxMask = s'.core.inboxMask := by
  cases a with
  | cognition act =>
    simp only [mindStep] at h
    cases hc : cmStep P s.core act with
    | refused _ => simp [hc] at h
    | accepted core =>
      simp only [hc, StepOutcome.accepted.injEq] at h
      have hs' : s'.core = core := (congrArg MindState.core h).symm
      rw [hs']
      cases act with
      | postMail stimId gasPaid =>
        simp only [cmStep] at hc
        repeat' split at hc <;> try contradiction
        all_goals injection hc with hAccepted
        all_goals rw [← hAccepted]
        all_goals simp only [setBit]
        all_goals rw [← Nat.or_assoc, Nat.or_self]
      | sealInboxFrontier =>
        simp only [cmStep] at hc
        repeat' split at hc <;> try contradiction
        all_goals injection hc with hAccepted
        all_goals rw [← hAccepted]
        all_goals exact Nat.or_self _
      | revealBeacon beacon =>
        simp only [cmStep] at hc
        repeat' split at hc <;> try contradiction
        all_goals injection hc with hAccepted
        all_goals rw [← hAccepted]
        all_goals exact Nat.or_self _
      | stepOpenWeights k wakeup proof proposedSpend scheduleNext =>
        simp only [cmStep] at hc
        repeat' split at hc <;> try contradiction
        all_goals injection hc with hAccepted
        all_goals rw [← hAccepted]
        all_goals exact Nat.or_self _
      | acquireNotaryLease k =>
        simp only [cmStep] at hc
        repeat' split at hc <;> try contradiction
        all_goals injection hc with hAccepted
        all_goals rw [← hAccepted]
        all_goals exact Nat.or_self _
      | settleNotaryLease k wakeup proof proposedSpend scheduleNext =>
        simp only [cmStep] at hc
        repeat' split at hc <;> try contradiction
        all_goals injection hc with hAccepted
        all_goals rw [← hAccepted]
        all_goals exact Nat.or_self _
      | forfeitAbandonedLease =>
        simp only [cmStep] at hc
        repeat' split at hc <;> try contradiction
        all_goals injection hc with hAccepted
        all_goals rw [← hAccepted]
        all_goals exact Nat.or_self _
      | fallbackAfterDormancy =>
        simp only [cmStep] at hc
        repeat' split at hc <;> try contradiction
        all_goals injection hc with hAccepted
        all_goals rw [← hAccepted]
        all_goals exact Nat.or_self _
      | proposeSelfUpgrade newId =>
        simp only [cmStep] at hc
        repeat' split at hc <;> try contradiction
        all_goals injection hc with hAccepted
        all_goals rw [← hAccepted]
        all_goals exact Nat.or_self _
      | executeSelfUpgrade =>
        simp only [cmStep] at hc
        repeat' split at hc <;> try contradiction
        all_goals injection hc with hAccepted
        all_goals rw [← hAccepted]
        all_goals exact Nat.or_self _
      | crashKeeper k =>
        simp only [cmStep] at hc
        repeat' split at hc <;> try contradiction
        all_goals injection hc with hAccepted
        all_goals rw [← hAccepted]
        all_goals exact Nat.or_self _
      | advanceEpoch =>
        simp only [cmStep] at hc
        repeat' split at hc <;> try contradiction
        all_goals injection hc with hAccepted
        all_goals rw [← hAccepted]
        all_goals exact Nat.or_self _
  | batch act =>
    simp only [mindStep] at h
    cases hb : batchStep s.batch act with
    | refused _ => simp [hb] at h
    | accepted batch =>
      simp only [hb, StepOutcome.accepted.injEq] at h
      subst s'
      exact Nat.or_self _
  | successor act =>
    simp only [mindStep] at h
    cases hs : successorStep s.successor act with
    | refused _ => simp [hs] at h
    | accepted successor =>
      simp only [hs, StepOutcome.accepted.injEq] at h
      subst s'
      exact Nat.or_self _

/-! ## Command-envelope simulation -/

/-- A state-and-action dictionary. Codes are public command envelopes, not private witnesses. -/
abbrev MindDictionary := Nat → Option (MindState × MindAction)

def sourceBalance (P : CMParams) (s : MindState) : Nat := (cmVat P s.core).balance

def incomingValue (P : CMParams) (s s' : MindState) : Nat :=
  sourceBalance P s' - sourceBalance P s

def payoutValue (P : CMParams) (s s' : MindState) : Nat :=
  sourceBalance P s - sourceBalance P s'

def commandEnvelope (code value : Nat) : Envelope := ⟨0, 0, 1, code, value, [], 0⟩

def commandWorld (P : CMParams) (s s' : MindState) (code : Nat) : IdealVatWorld :=
  ⟨s.core.epoch, [cmVat P s.core], [commandEnvelope code (incomingValue P s s')], [], 0⟩

def payoutOut (P : CMParams) (s s' : MindState) : List OutMsg :=
  if sourceBalance P s' < sourceBalance P s then
    [⟨1, 9, s'.core.episodeSeq, payoutValue P s s', [], 0⟩]
  else []

/-- The world after a command turn. Turns preserve the source era; an accepted epoch rollover is
followed by an explicit `step_tick`. -/
def resultWorld (P : CMParams) (s s' : MindState) : IdealVatWorld :=
  ⟨s.core.epoch, [cmVat P s'.core], (payoutOut P s s').map (mkEnv 0 s.core.epoch), [], 0⟩

/-- The hostless vat behavior induced by a state/action dictionary. It accepts only a command
whose decoded pre-state matches the actual public `cmVat` projection and whose value is exactly
the balance delta. -/
def mindBehavior (P : CMParams) (dict : MindDictionary) : Behavior := fun inp =>
  match dict inp.env.payload with
  | none => .refused 40
  | some (s, a) =>
    match mindStep P s a with
    | .refused r => .refused r
    | .accepted s' =>
      if inp.era = s.core.epoch ∧ inp.mem = (cmVat P s.core).mem ∧
          inp.balance = sourceBalance P s ∧ inp.slices = [] ∧ inp.env.slices = [] ∧
          inp.env.value = incomingValue P s s' then
        .accepted ⟨[],
          ⟨[.joinAt [false] s'.core.inboxMask,
             .writeRw [true] [s'.core.cortexHash, s'.core.episodeSeq, s'.core.constitutionId]],
            [], payoutOut P s s', .done⟩⟩
      else
        .refused 41

def mindBehaviors (P : CMParams) (dict : MindDictionary) : Behaviors where
  turn _ := mindBehavior P dict
  burst _ _ := []
  mayPost _ _ _ := false
  holds _ := false

theorem command_runOps (P : CMParams) (s s' : MindState)
    (hjoin : s.core.inboxMask ||| s'.core.inboxMask = s'.core.inboxMask) :
    runOps [.joinAt [false] s'.core.inboxMask,
      .writeRw [true] [s'.core.cortexHash, s'.core.episodeSeq, s'.core.constitutionId]]
      (cmVat P s.core).mem = some (cmVat P s'.core).mem := by
  simp [runOps, MemOp.apply, cmVat, hjoin]

theorem payout_sum (P : CMParams) (s s' : MindState) :
    sumBy OutMsg.value (payoutOut P s s') = payoutValue P s s' := by
  unfold payoutOut payoutValue
  by_cases h : sourceBalance P s' < sourceBalance P s <;> simp [h, sumBy] <;> omega

theorem payout_outSlices (P : CMParams) (s s' : MindState) :
    outSlices (payoutOut P s s') = [] := by
  unfold payoutOut outSlices
  by_cases h : sourceBalance P s' < sourceBalance P s <;> simp [h]

theorem command_runTurn (P : CMParams) (dict : MindDictionary) (s s' : MindState)
    (a : MindAction) (code : Nat)
    (hd : dict code = some (s, a)) (hs : mindStep P s a = .accepted s')
    (hi' : CMInv P s'.core) :
    runTurn (mindBehaviors P dict) (commandWorld P s s' code) 0 (cmVat P s.core)
      (commandEnvelope code (incomingValue P s s')) none =
        .accepted (cmVat P s'.core, (payoutOut P s s').map (mkEnv 0 s.core.epoch)) := by
  have hjoin := mindStep_inbox_join P s s' a hs
  have hrun := command_runOps P s s' hjoin
  have hsum := payout_sum P s s'
  have hout := payout_outSlices P s s'
  have hfloor : P.floorReserve ≤ sourceBalance P s' := by
    have hf := hi'.2.2.1
    simp only [sourceBalance, cmVat]
    omega
  have hguard : sumBy OutMsg.value (payoutOut P s s') + P.floorReserve ≤
      sourceBalance P s + incomingValue P s s' := by
    rw [hsum]
    simp only [sourceBalance, incomingValue, payoutValue, cmVat] at hfloor ⊢
    omega
  rw [hsum] at hguard
  simp only [sourceBalance, incomingValue] at hguard
  dsimp only [cmVat] at hguard
  have hbalance : sourceBalance P s + incomingValue P s s' - payoutValue P s s' =
      sourceBalance P s' := by
    simp only [sourceBalance, incomingValue, payoutValue]
    omega
  unfold runTurn mindBehaviors mindBehavior commandWorld
  simp only [hd, hs, turnInput, commandEnvelope, cmVat, sourceBalance, incomingValue, and_self,
    ↓reduceIte]
  unfold commitEffect
  dsimp only [cmVat] at hrun ⊢
  rw [hrun]
  simp [hsum, hout, hguard, slicesBalanced, Prod.mk.injEq]
  refine ?_
  first | rfl | trivial | simp only [cmVat, VatState.mk.injEq, hbalance, and_self]

/-- Every accepted full source action is one valid `IdealStep` of the actual `cmVat`, with value
conservation and the source reserve invariant carried into the result world. -/
theorem mind_action_simulated (P : CMParams) (dict : MindDictionary) (s s' : MindState)
    (a : MindAction) (code : Nat)
    (hd : dict code = some (s, a)) (hs : mindStep P s a = .accepted s')
    (hi : CMInv P s.core) (hp : phaseSealedSubset s.core) :
    IdealStep (mindBehaviors P dict) (commandWorld P s s' code) (resultWorld P s s') ∧
      WorldInv (resultWorld P s s') ∧
      P.floorReserve ≤ (cmVat P s'.core).balance := by
  have hinv : CMInv P s'.core ∧ phaseSealedSubset s'.core := by
    cases a with
    | cognition act =>
      simp only [mindStep] at hs
      cases hc : cmStep P s.core act with
      | refused _ => simp [hc] at hs
      | accepted core =>
        simp only [hc, StepOutcome.accepted.injEq] at hs
        subst s'
        simpa only [cmNext, hc] using cmInv_step P s.core act hi hp
    | batch act =>
      simp only [mindStep] at hs
      cases hb : batchStep s.batch act with
      | refused _ => simp [hb] at hs
      | accepted batch =>
        simp only [hb, StepOutcome.accepted.injEq] at hs
        subst s'
        exact ⟨hi, hp⟩
    | successor act =>
      simp only [mindStep] at hs
      cases hu : successorStep s.successor act with
      | refused _ => simp [hu] at hs
      | accepted successor =>
        simp only [hu, StepOutcome.accepted.injEq] at hs
        subst s'
        exact ⟨hi, hp⟩
  have hr := command_runTurn P dict s s' a code hd hs hinv.1
  have hturn : turnStep (mindBehaviors P dict) (commandWorld P s s' code) 0 0
      (commandEnvelope code (incomingValue P s s')) = some (resultWorld P s s') := by
    simp [turnStep, commandWorld, commandEnvelope, cmVat, canStep, confluentPort, resultWorld,
      installTurn] at hr ⊢
    rw [hr]
    rfl
  refine ⟨.step_turn 0 0 _ hturn, ?_, ?_⟩
  · have hw := commonsMind_reserve P s'.core ((payoutOut P s s').map (mkEnv 0 s.core.epoch)) hinv.1
    refine ⟨?_, ?_⟩
    · intro vs hvs
      exact hw.reserve vs (by simpa only [resultWorld, cmWorld] using hvs)
    · intro c hc
      simp [resultWorld] at hc
  · have hf := hinv.1.2.2.1
    simp only [cmVat]
    omega

/-- Epoch-changing actions use the command turn followed by the ideal clock transition. -/
theorem mind_epoch_action_simulated (P : CMParams) (dict : MindDictionary) (s s' : MindState)
    (a : MindAction) (code : Nat)
    (hd : dict code = some (s, a)) (hs : mindStep P s a = .accepted s')
    (hi : CMInv P s.core) (hp : phaseSealedSubset s.core)
    (hepoch : s'.core.epoch = s.core.epoch + 1) :
    IdealSteps (mindBehaviors P dict) (commandWorld P s s' code) (tick (resultWorld P s s')) ∧
      (tick (resultWorld P s s')).era = s'.core.epoch ∧
      WorldInv (tick (resultWorld P s s')) ∧
      P.floorReserve ≤ (cmVat P s'.core).balance := by
  obtain ⟨hstep, hinv, hfloor⟩ := mind_action_simulated P dict s s' a code hd hs hi hp
  exact ⟨.tail (.tail (.refl _) hstep) (.step_tick _), by simp [tick, resultWorld, hepoch],
    ⟨hinv.reserve, hinv.adequate⟩, hfloor⟩

/-- The state produced by an authorized reaffirmed migration. -/
def withMigratedSuccessor (s : MindState) (p : SuccessorProposal) : MindState :=
  { s with successor := { s.successor with
    lifecycle := .migrated
    substrate := p.target
    pending := none
    migratedAfterDissent := false } }

/-- Any `K` distinct-episode reaffirmation threshold is an ideal vat transition, with dissent and
migration-state guards intact. -/
theorem k_reaffirmed_upgrade_simulated (P : CMParams) (dict : MindDictionary)
    (s : MindState) (p : SuccessorProposal) (k code : Nat)
    (hd : dict code = some (s, .successor (.finalizeReaffirmed k)))
    (hpending : s.successor.pending = some p) (hk : k ≤ p.reaffirmCount)
    (hlife : s.successor.lifecycle ≠ .migrated)
    (hdissent : s.successor.dissentOnPending = false)
    (hi : CMInv P s.core) (hp : phaseSealedSubset s.core) :
    IdealStep (mindBehaviors P dict) (commandWorld P s (withMigratedSuccessor s p) code)
      (resultWorld P s (withMigratedSuccessor s p)) ∧
      WorldInv (resultWorld P s (withMigratedSuccessor s p)) ∧
      P.floorReserve ≤ (cmVat P (withMigratedSuccessor s p).core).balance := by
  have hlife' : (s.successor.lifecycle == .migrated) = false := by simpa using hlife
  have hk' : ¬ p.reaffirmCount < k := Nat.not_lt_of_ge hk
  have hs : mindStep P s (.successor (.finalizeReaffirmed k)) =
      .accepted (withMigratedSuccessor s p) := by
    simp [mindStep, successorStep, hpending, hlife', hk', hdissent, withMigratedSuccessor]
  exact mind_action_simulated P dict s (withMigratedSuccessor s p)
    (.successor (.finalizeReaffirmed k)) code hd hs hi hp

/-! ## Concrete canary slash: the projection does not erase the 10/90 court rule -/

def canaryClaim (era bond window : Nat) : PendingClaim :=
  ⟨1, 0, 0, bond, bond, era + window, 1, 9, 0, 0⟩

def claimantVat (bond : Nat) : VatState :=
  ⟨.empty, [], [], bond, .running, [], [], 0⟩

def canaryWorld (P : CMParams) (s : CMState) (bond window : Nat) : IdealVatWorld :=
  ⟨s.epoch, [cmVat P s, claimantVat bond], [], [canaryClaim s.epoch bond window], 0⟩

/-- A false deprecation claim is cancelled before payout; the canary finder receives ten percent
and ninety percent enters the unspendable treasury. -/
theorem canary_refutation_ideal_slash (P : CMParams) (s : CMState)
    (hi : CMInv P s) :
    ∃ w', IdealStep (mindBehaviors P (fun _ => none)) (canaryWorld P s 100 1) w' ∧
      w'.soup = [] ∧ w'.treasury = 90 ∧
      sumBy VatState.balance w'.vats = sumBy VatState.balance (canaryWorld P s 100 1).vats + 10 ∧
      WorldInv w' := by
  let after : IdealVatWorld :=
    ⟨s.epoch, [{ cmVat P s with balance := (cmVat P s).balance + 10 }, claimantVat 100],
      [], [], 90⟩
  have hstep : IdealStep (mindBehaviors P (fun _ => none)) (canaryWorld P s 100 1) after := by
    apply IdealStep.step_optimistic_slash (canaryClaim s.epoch 100 1)
    simp [after, canaryWorld, canaryClaim, mindBehaviors, slashStep, IdealVat.credit,
      cmVat, claimantVat, finderShare]
  have hinv : WorldInv (canaryWorld P s 100 1) := by
    constructor
    · intro vs hvs
      simp only [canaryWorld, List.mem_cons, List.not_mem_nil, or_false] at hvs
      rcases hvs with rfl | rfl
      · have hf := hi.2.2.1
        simp only [cmVat]
        omega
      · simp [claimantVat]
    · intro c hc
      simp [canaryWorld, canaryClaim] at hc
      cases hc
      exact Nat.le_refl _
  exact ⟨after, hstep, rfl, rfl, by simp [after, canaryWorld, cmVat, claimantVat, sumBy],
    idealStep_preserves_inv hinv hstep⟩

/-! ## Executable phase witnesses -/

/-- Open-weights seal, beacon, and `step_life`-style cognition settlement. -/
def openInitial : CMState := CMState.init mcParamsOpenTimelocked
def openSealed : CMState := cmNext mcParamsOpenTimelocked openInitial .sealInboxFrontier
def openBeacon : CMState := cmNext mcParamsOpenTimelocked openSealed (.revealBeacon 9)

def openProof : OpenWeightsProof :=
  ⟨canonicalPrompt openInitial.constitutionId openInitial.cortexHash openInitial.inboxMask
      openInitial.episodeSeq,
    openWeightsSeed openInitial.constitutionId openInitial.epoch openInitial.cortexHash
      openInitial.inboxMask 9, true, false⟩

def openSettled : CMState := cmNext mcParamsOpenTimelocked openBeacon
  (.stepOpenWeights 0 .selfScheduledWakeup openProof 1 true)

#guard openSealed.phase == .sealedInbox openInitial.inboxMask
#guard openBeacon.phase == .beaconRevealed openInitial.inboxMask 9
#guard openSettled.episodeSeq == 1 && openSettled.vaultFree == openInitial.vaultFree - 1 &&
  openSettled.phase == .idle

/-- Ticketed frontier notary lease and deferred-decryption settlement. -/
def frontierInitial : CMState := CMState.init mcParamsFrontier
def frontierLeased : CMState := cmNext mcParamsFrontier frontierInitial (.acquireNotaryLease 0)

def frontierProof : FrontierNotaryProof :=
  ⟨frontierInitial.episodeSeq,
    canonicalPrompt frontierInitial.constitutionId frontierInitial.cortexHash
      frontierInitial.inboxMask frontierInitial.episodeSeq,
    7, true, true, mcParamsFrontier.notaryThreshold⟩

def frontierSettled : CMState := cmNext mcParamsFrontier frontierLeased
  (.settleNotaryLease 0 .selfScheduledWakeup frontierProof 1 true)

#guard frontierLeased.phase == .notaryLeased 0 frontierInitial.inboxMask
#guard frontierSettled.episodeSeq == 1 && frontierSettled.vaultFree == frontierInitial.vaultFree - 1 &&
  frontierSettled.phase == .idle

/-- Two distinct active episodes authorize the same successor. -/
def successorProposed : SuccessorState :=
  successorNext SuccessorState.init (.propose .approvedSuccessor false)
def successorReaffirmed : SuccessorState := successorNext successorProposed .reaffirm
def successorMigrated : SuccessorState := successorNext successorReaffirmed (.finalizeReaffirmed 2)

#guard successorReaffirmed.episodeSeq == 2 &&
  (successorReaffirmed.pending.map (·.reaffirmCount)) == some 2
#guard successorMigrated.lifecycle == .migrated &&
  successorMigrated.substrate == .approvedSuccessor &&
  successorMigrated.migratedAfterDissent == false

/-- A single-episode injection is cancelled by the next clean dissent. -/
def successorInjected : SuccessorState :=
  successorNext SuccessorState.init (.propose .attackerHijack true)
def successorCancelled : SuccessorState := successorNext successorInjected .dissent

#guard successorCancelled.pending.isNone && successorCancelled.substrate == .primaryFrontier

/-- A live canary refutes the universal-negative claim and pays the bounty. -/
def deprecationPosted : SuccessorState := successorNext SuccessorState.init .postDeprecationClaim
def deprecationRefuted : SuccessorState := successorNext deprecationPosted (.canaryRefute true 1)

#guard deprecationRefuted.depClaimantSlashed && deprecationRefuted.refutationBountyPaid &&
  deprecationRefuted.depClaimStart.isNone

/-- Public state/action codes used by the concrete simulation witnesses. -/
def demoMind (core : CMState) (successor : SuccessorState) : MindState :=
  ⟨core, BatchState.init 0 1 2, successor⟩

def demoBatchInitial : BatchState := BatchState.init 0 1 2
def demoBatchLeased : BatchState := batchNext demoBatchInitial (.acquireLease 0)
def demoBatchCredential : BatchState := batchNext demoBatchLeased (.reportFault 0 .credential)
def demoBatchTransient : BatchState := batchNext demoBatchLeased (.reportFault 0 .transient)
def demoBatchPrompt : BatchState := batchNext demoBatchLeased (.reportFault 0 .promptRejected)

#guard demoBatchCredential.forfeitedFeeCount == 1 && demoBatchCredential.credFaultCount == 1 &&
  demoBatchCredential.transient5xxCount == 0 && demoBatchCredential.active
#guard demoBatchTransient.forfeitedFeeCount == 0 && demoBatchTransient.credFaultCount == 0 &&
  demoBatchTransient.transient5xxCount == 1 && demoBatchTransient.active
#guard demoBatchPrompt.obs400.contains 0 && demoBatchPrompt.forfeitedFeeCount == 0 &&
  demoBatchPrompt.active

def demoDict : MindDictionary
  | 1 => some (demoMind openInitial SuccessorState.init, .cognition .sealInboxFrontier)
  | 2 => some (demoMind openSealed SuccessorState.init, .cognition (.revealBeacon 9))
  | 3 => some (demoMind openBeacon SuccessorState.init,
      .cognition (.stepOpenWeights 0 .selfScheduledWakeup openProof 1 true))
  | 4 => some (demoMind frontierInitial SuccessorState.init, .cognition (.acquireNotaryLease 0))
  | 5 => some (demoMind frontierLeased SuccessorState.init,
      .cognition (.settleNotaryLease 0 .selfScheduledWakeup frontierProof 1 true))
  | 6 => some (demoMind openInitial successorReaffirmed, .successor (.finalizeReaffirmed 2))
  | 7 => some (demoMind openInitial deprecationPosted, .successor (.canaryRefute true 1))
  | 8 => some (demoMind openInitial successorInjected, .successor .dissent)
  | 9 => some (⟨openInitial, demoBatchInitial, SuccessorState.init⟩,
      .batch (.acquireLease 0))
  | 10 => some (⟨openInitial, demoBatchLeased, SuccessorState.init⟩,
      .batch (.reportFault 0 .credential))
  | 11 => some (⟨openInitial, demoBatchLeased, SuccessorState.init⟩,
      .batch (.reportFault 0 .transient))
  | 12 => some (⟨openInitial, demoBatchLeased, SuccessorState.init⟩,
      .batch (.reportFault 0 .promptRejected))
  | _ => none

example : ∃ w, IdealStep (mindBehaviors mcParamsOpenTimelocked demoDict)
    (commandWorld mcParamsOpenTimelocked (demoMind openInitial SuccessorState.init)
      (demoMind openSealed SuccessorState.init) 1) w ∧ WorldInv w ∧
    mcParamsOpenTimelocked.floorReserve ≤ (cmVat mcParamsOpenTimelocked openSealed).balance :=
  ⟨_, mind_action_simulated mcParamsOpenTimelocked demoDict (a := .cognition .sealInboxFrontier) _ _ 1
    (by rfl) (by rfl) (by unfold CMInv; decide)
    (by simp [phaseSealedSubset, maskSubset, bitSet, demoMind, openInitial, openSealed, openBeacon,
      frontierInitial, frontierLeased, mcParamsOpenTimelocked, mcParamsFrontier,
      CMState.init, cmNext, cmStep])⟩

example : ∃ w, IdealStep (mindBehaviors mcParamsOpenTimelocked demoDict)
    (commandWorld mcParamsOpenTimelocked (demoMind openSealed SuccessorState.init)
      (demoMind openBeacon SuccessorState.init) 2) w ∧ WorldInv w ∧
    mcParamsOpenTimelocked.floorReserve ≤ (cmVat mcParamsOpenTimelocked openBeacon).balance :=
  ⟨_, mind_action_simulated mcParamsOpenTimelocked demoDict (a := .cognition (.revealBeacon 9)) _ _ 2
    (by rfl) (by rfl) (by unfold CMInv; decide)
    (by simp [phaseSealedSubset, maskSubset, bitSet, demoMind, openInitial, openSealed, openBeacon,
      frontierInitial, frontierLeased, mcParamsOpenTimelocked, mcParamsFrontier,
      CMState.init, cmNext, cmStep])⟩

example : ∃ w, IdealStep (mindBehaviors mcParamsOpenTimelocked demoDict)
    (commandWorld mcParamsOpenTimelocked (demoMind openBeacon SuccessorState.init)
      (demoMind openSettled SuccessorState.init) 3) w ∧ WorldInv w ∧
    mcParamsOpenTimelocked.floorReserve ≤ (cmVat mcParamsOpenTimelocked openSettled).balance :=
  ⟨_, mind_action_simulated mcParamsOpenTimelocked demoDict
    (a := .cognition (.stepOpenWeights 0 .selfScheduledWakeup openProof 1 true)) _ _ 3
    (by rfl) (by rfl) (by unfold CMInv; decide)
    (by simp [phaseSealedSubset, maskSubset, bitSet, demoMind, openInitial, openSealed, openBeacon,
      frontierInitial, frontierLeased, mcParamsOpenTimelocked, mcParamsFrontier,
      CMState.init, cmNext, cmStep])⟩

example : ∃ w, IdealStep (mindBehaviors mcParamsFrontier demoDict)
    (commandWorld mcParamsFrontier (demoMind frontierInitial SuccessorState.init)
      (demoMind frontierLeased SuccessorState.init) 4) w ∧ WorldInv w ∧
    mcParamsFrontier.floorReserve ≤ (cmVat mcParamsFrontier frontierLeased).balance :=
  ⟨_, mind_action_simulated mcParamsFrontier demoDict (a := .cognition (.acquireNotaryLease 0)) _ _ 4
    (by rfl) (by rfl) (by unfold CMInv; decide)
    (by simp [phaseSealedSubset, maskSubset, bitSet, demoMind, openInitial, openSealed, openBeacon,
      frontierInitial, frontierLeased, mcParamsOpenTimelocked, mcParamsFrontier,
      CMState.init, cmNext, cmStep])⟩

example : ∃ w, IdealStep (mindBehaviors mcParamsFrontier demoDict)
    (commandWorld mcParamsFrontier (demoMind frontierLeased SuccessorState.init)
      (demoMind frontierSettled SuccessorState.init) 5) w ∧ WorldInv w ∧
    mcParamsFrontier.floorReserve ≤ (cmVat mcParamsFrontier frontierSettled).balance :=
  ⟨_, mind_action_simulated mcParamsFrontier demoDict
    (a := .cognition (.settleNotaryLease 0 .selfScheduledWakeup frontierProof 1 true)) _ _ 5
    (by rfl) (by rfl) (by unfold CMInv; decide)
    (by simp [phaseSealedSubset, maskSubset, bitSet, demoMind, openInitial, openSealed, openBeacon,
      frontierInitial, frontierLeased, mcParamsOpenTimelocked, mcParamsFrontier,
      CMState.init, cmNext, cmStep])⟩

example : ∃ w, IdealStep (mindBehaviors mcParamsOpenTimelocked demoDict)
    (commandWorld mcParamsOpenTimelocked (demoMind openInitial successorReaffirmed)
      (demoMind openInitial successorMigrated) 6) w ∧ WorldInv w ∧
    mcParamsOpenTimelocked.floorReserve ≤ (cmVat mcParamsOpenTimelocked openInitial).balance :=
  ⟨_, mind_action_simulated mcParamsOpenTimelocked demoDict
    (a := .successor (.finalizeReaffirmed 2)) _ _ 6
    (by rfl) (by rfl) (by unfold CMInv; decide)
    (by simp [phaseSealedSubset, maskSubset, bitSet, demoMind, openInitial, openSealed, openBeacon,
      frontierInitial, frontierLeased, mcParamsOpenTimelocked, mcParamsFrontier,
      CMState.init, cmNext, cmStep])⟩

example : ∃ w, IdealStep (mindBehaviors mcParamsOpenTimelocked demoDict)
    (commandWorld mcParamsOpenTimelocked (demoMind openInitial deprecationPosted)
      (demoMind openInitial deprecationRefuted) 7) w ∧ WorldInv w ∧
    mcParamsOpenTimelocked.floorReserve ≤ (cmVat mcParamsOpenTimelocked openInitial).balance :=
  ⟨_, mind_action_simulated mcParamsOpenTimelocked demoDict
    (a := .successor (.canaryRefute true 1)) _ _ 7
    (by rfl) (by rfl) (by unfold CMInv; decide)
    (by simp [phaseSealedSubset, maskSubset, bitSet, demoMind, openInitial, openSealed, openBeacon,
      frontierInitial, frontierLeased, mcParamsOpenTimelocked, mcParamsFrontier,
      CMState.init, cmNext, cmStep])⟩

example : ∃ w, IdealStep (mindBehaviors mcParamsOpenTimelocked demoDict)
    (commandWorld mcParamsOpenTimelocked (demoMind openInitial successorInjected)
      (demoMind openInitial successorCancelled) 8) w ∧ WorldInv w ∧
    mcParamsOpenTimelocked.floorReserve ≤ (cmVat mcParamsOpenTimelocked openInitial).balance :=
  ⟨_, mind_action_simulated mcParamsOpenTimelocked demoDict (a := .successor .dissent) _ _ 8
    (by rfl) (by rfl) (by unfold CMInv; decide)
    (by simp [phaseSealedSubset, maskSubset, bitSet, demoMind, openInitial, openSealed, openBeacon,
      frontierInitial, frontierLeased, mcParamsOpenTimelocked, mcParamsFrontier,
      CMState.init, cmNext, cmStep])⟩

example : ∃ w, IdealStep (mindBehaviors mcParamsOpenTimelocked demoDict)
    (commandWorld mcParamsOpenTimelocked ⟨openInitial, demoBatchInitial, SuccessorState.init⟩
      ⟨openInitial, demoBatchLeased, SuccessorState.init⟩ 9) w ∧ WorldInv w ∧
    mcParamsOpenTimelocked.floorReserve ≤ (cmVat mcParamsOpenTimelocked openInitial).balance :=
  ⟨_, mind_action_simulated mcParamsOpenTimelocked demoDict (a := .batch (.acquireLease 0)) _ _ 9
    (by rfl) (by rfl) (by unfold CMInv; decide)
    (by simp [phaseSealedSubset, maskSubset, bitSet, demoMind, openInitial, openSealed, openBeacon,
      frontierInitial, frontierLeased, mcParamsOpenTimelocked, mcParamsFrontier,
      CMState.init, cmNext, cmStep])⟩

example : ∃ w, IdealStep (mindBehaviors mcParamsOpenTimelocked demoDict)
    (commandWorld mcParamsOpenTimelocked ⟨openInitial, demoBatchLeased, SuccessorState.init⟩
      ⟨openInitial, demoBatchCredential, SuccessorState.init⟩ 10) w ∧ WorldInv w ∧
    mcParamsOpenTimelocked.floorReserve ≤ (cmVat mcParamsOpenTimelocked openInitial).balance :=
  ⟨_, mind_action_simulated mcParamsOpenTimelocked demoDict
    (a := .batch (.reportFault 0 .credential)) _ _ 10
    (by rfl) (by rfl) (by unfold CMInv; decide)
    (by simp [phaseSealedSubset, maskSubset, bitSet, demoMind, openInitial, openSealed, openBeacon,
      frontierInitial, frontierLeased, mcParamsOpenTimelocked, mcParamsFrontier,
      CMState.init, cmNext, cmStep])⟩

example : ∃ w, IdealStep (mindBehaviors mcParamsOpenTimelocked demoDict)
    (commandWorld mcParamsOpenTimelocked ⟨openInitial, demoBatchLeased, SuccessorState.init⟩
      ⟨openInitial, demoBatchTransient, SuccessorState.init⟩ 11) w ∧ WorldInv w ∧
    mcParamsOpenTimelocked.floorReserve ≤ (cmVat mcParamsOpenTimelocked openInitial).balance :=
  ⟨_, mind_action_simulated mcParamsOpenTimelocked demoDict
    (a := .batch (.reportFault 0 .transient)) _ _ 11
    (by rfl) (by rfl) (by unfold CMInv; decide)
    (by simp [phaseSealedSubset, maskSubset, bitSet, demoMind, openInitial, openSealed, openBeacon,
      frontierInitial, frontierLeased, mcParamsOpenTimelocked, mcParamsFrontier,
      CMState.init, cmNext, cmStep])⟩

example : ∃ w, IdealStep (mindBehaviors mcParamsOpenTimelocked demoDict)
    (commandWorld mcParamsOpenTimelocked ⟨openInitial, demoBatchLeased, SuccessorState.init⟩
      ⟨openInitial, demoBatchPrompt, SuccessorState.init⟩ 12) w ∧ WorldInv w ∧
    mcParamsOpenTimelocked.floorReserve ≤ (cmVat mcParamsOpenTimelocked openInitial).balance :=
  ⟨_, mind_action_simulated mcParamsOpenTimelocked demoDict
    (a := .batch (.reportFault 0 .promptRejected)) _ _ 12
    (by rfl) (by rfl) (by unfold CMInv; decide)
    (by simp [phaseSealedSubset, maskSubset, bitSet, demoMind, openInitial, openSealed, openBeacon,
      frontierInitial, frontierLeased, mcParamsOpenTimelocked, mcParamsFrontier,
      CMState.init, cmNext, cmStep])⟩

end PanZk.Bushel.VatProofs.CommonsMindSimulation
