-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Tactics
import Dsig.Tactics.StdAxioms
import Dsig.Prelude.CollisionIn

/-!
# `$DREGG` Bond Vaults, Payment/Slash Split Conservation & Sybil-Capped Reputation

Models `crates/dreggference-wire/src/protocol.rs` and `crates/dreggference-program/src/processor.rs`:
1. Exact wire lengths for `ProtocolConfig` (`174 B`), `OperatorBond` (`168 B`), and `ModelRecord` (`206 B`).
2. Universal `u64` conservation for `compute_payment_split`, the split of every `DRGTAB01`
   escrow claim payout (`100%` worker / `0%` treasury in `$DREGG`, `85/15` in SOL/SPL, net of
   model royalty), and `10/90` `compute_slash_split` (`SLASH_FINDER_BPS = 1000`, rejecting `slash_bps = 0`).
3. The bond over time: no stake is withdrawn while a dispute is open
   (`no_withdrawal_while_disputed`), and stake leaves only after every verdict a timely dispute could
   reach (`withdrawal_after_every_verdict`, `withdrawal_after_court_window`); a delay no longer than
   the challenge window fails (`short_delay_empties_bond`).
4. Sybil-capped reputation weight monotonicity (`min(bond, cap) * isqrt(min(epochs, maxClean) + 1)`)
   and `4x` cap, plus re-bond clean-epoch reset.
5. The no-wash law: credit attached to settled tab volume, capped by the fee the protocol
   captured, makes every self-dealt (`payer == operator`) tab lose at least its transaction fee;
   uncapped credit on a `0%`-fee `$DREGG` tab admits a profitable zero-compute wash trade.

All deployed constants are theorem parameters instantiated at the end.
-/

namespace Dreggference.VaultInvariants

open Dreggference.Tactics

set_option autoImplicit false

/-! ## 1. Wire Layouts (`ProtocolConfig`, `OperatorBond`) -/

structure ProtocolConfig where
  authority : Digest32
  dreggMint : Digest32
  builderTreasury : Digest32
  colDisputeProgramId : Digest32
  treasuryBps : UInt16
  slashBps : UInt16
  unbondSlots : UInt64
  challengeWindowSlots : UInt64
  maxBondCap : UInt64
  minOperatorBond : UInt64
  dreggDecimals : UInt8
  bump : UInt8
  deriving DecidableEq

def encodeProtocolConfig (disc : Vector UInt8 8) (c : ProtocolConfig) : List UInt8 :=
  disc.toList ++ c.authority.toList ++ c.dreggMint.toList ++
  c.builderTreasury.toList ++ c.colDisputeProgramId.toList ++
  leBytes c.treasuryBps.toNat 2 ++ leBytes c.slashBps.toNat 2 ++
  leBytes c.unbondSlots.toNat 8 ++ leBytes c.challengeWindowSlots.toNat 8 ++
  leBytes c.maxBondCap.toNat 8 ++ leBytes c.minOperatorBond.toNat 8 ++
  [c.dreggDecimals, c.bump]

theorem protocolConfig_encoded_length (disc : Vector UInt8 8) (c : ProtocolConfig) :
    (encodeProtocolConfig disc c).length = 174 := by
  simp [encodeProtocolConfig, leBytes_length]

structure OperatorBond where
  operator : Digest32
  vault : Digest32
  bondedAmount : UInt64
  unbondingAmount : UInt64
  unbondRequestedSlot : UInt64
  unbondReadySlot : UInt64
  withdrawLockedUntilSlot : UInt64
  epochsClean : UInt64
  reputationWeight : BitVec 128
  slashedCount : UInt32
  activeChallenges : UInt32
  activeDisputes : UInt32
  totalSlashed : UInt64
  autoCompound : UInt8
  active : UInt8
  bump : UInt8
  vaultBump : UInt8
  lastCleanEpoch : UInt64
  deriving DecidableEq

def encodeOperatorBond (disc : Vector UInt8 8) (b : OperatorBond) : List UInt8 :=
  disc.toList ++ b.operator.toList ++ b.vault.toList ++
  leBytes b.bondedAmount.toNat 8 ++ leBytes b.unbondingAmount.toNat 8 ++
  leBytes b.unbondRequestedSlot.toNat 8 ++ leBytes b.unbondReadySlot.toNat 8 ++
  leBytes b.withdrawLockedUntilSlot.toNat 8 ++ leBytes b.epochsClean.toNat 8 ++
  leBytes b.reputationWeight.toNat 16 ++ leBytes b.slashedCount.toNat 4 ++
  leBytes b.activeChallenges.toNat 4 ++ leBytes b.activeDisputes.toNat 4 ++
  leBytes b.totalSlashed.toNat 8 ++
  [b.autoCompound, b.active, b.bump, b.vaultBump] ++ leBytes b.lastCleanEpoch.toNat 8

theorem operatorBond_encoded_length (disc : Vector UInt8 8) (b : OperatorBond) :
    (encodeOperatorBond disc b).length = 168 := by
  simp [encodeOperatorBond, leBytes_length]

/-- On-chain `DRGMODL2` `ModelRecord` supporting both 1-layer (`numLayers = 1`) and
    multi-matrix LLM `ModelManifest` (`numLayers in 2..=512`) under a single PDA (`206 B`). -/
structure ModelRecord where
  modelId : UInt64
  registrar : Digest32
  ptq1MerkleRoot : Digest32
  dimM : UInt32
  dimK : UInt32
  dimN : UInt32
  dimR : UInt32
  numLayers : UInt32
  blockAdmissibleFlag : UInt8
  creatorRoyaltyPubkey : Digest32
  royaltyBps : UInt16
  bump : UInt8
  wMatRoot : Digest32
  hMatRoot : Digest32
  caseALen : UInt32
  scaleMode : UInt8
  scaleShiftS : UInt8
  deriving DecidableEq

def encodeModelRecord (disc : Vector UInt8 8) (m : ModelRecord) : List UInt8 :=
  disc.toList ++ leBytes m.modelId.toNat 8 ++ m.registrar.toList ++
  m.ptq1MerkleRoot.toList ++ leBytes m.dimM.toNat 4 ++ leBytes m.dimK.toNat 4 ++
  leBytes m.dimN.toNat 4 ++ leBytes m.dimR.toNat 4 ++ leBytes m.numLayers.toNat 4 ++
  [m.blockAdmissibleFlag] ++ m.creatorRoyaltyPubkey.toList ++
  leBytes m.royaltyBps.toNat 2 ++ [m.bump] ++
  m.wMatRoot.toList ++ m.hMatRoot.toList ++ leBytes m.caseALen.toNat 4 ++
  [m.scaleMode, m.scaleShiftS]

theorem modelRecord_encoded_length (disc : Vector UInt8 8) (m : ModelRecord) :
    (encodeModelRecord disc m).length = 206 := by
  simp [encodeModelRecord, leBytes_length]

/-! ## 2. Exact Payment Split & `10/90` Slash Conservation (`SLASH_FINDER_BPS = 1000`) -/

/-- `PaymentSplit` of `protocol.rs`: the three payees of one escrow claim payout. -/

structure PaymentSplit where
  creatorRoyalty : Nat
  workerPayout : Nat
  treasuryPayout : Nat
  deriving DecidableEq, Repr

def PaymentSplit.totalSum (s : PaymentSplit) : Nat :=
  s.creatorRoyalty + s.workerPayout + s.treasuryPayout

/-- `compute_payment_split`. The Rust refuses `royalty_bps > BPS_DENOM` and
    `treasury_bps > BPS_DENOM`; the theorems below carry those bounds as hypotheses. -/
def computePaymentSplit (bpsDenom totalAmount : Nat) (isDregg : Bool)
    (treasuryBps royaltyBps : Nat) : PaymentSplit :=
  let creatorRoyalty := (totalAmount * royaltyBps) / bpsDenom
  let net := totalAmount - creatorRoyalty
  let treasuryPayout := if isDregg then 0 else (net * treasuryBps) / bpsDenom
  let workerPayout := net - treasuryPayout
  { creatorRoyalty := creatorRoyalty
    workerPayout := workerPayout
    treasuryPayout := treasuryPayout }

theorem payment_split_conserves_total
    {bpsDenom totalAmount treasuryBps royaltyBps : Nat} (isDregg : Bool)
    (hDenom : 0 < bpsDenom) (hRoy : royaltyBps ≤ bpsDenom) (hTreas : treasuryBps ≤ bpsDenom) :
    (computePaymentSplit bpsDenom totalAmount isDregg treasuryBps royaltyBps).totalSum =
      totalAmount := by
  unfold computePaymentSplit PaymentSplit.totalSum
  have h1 : (totalAmount * royaltyBps) / bpsDenom ≤ totalAmount :=
    mul_div_le_of_le hDenom hRoy
  cases isDregg with
  | true =>
    simp only [ite_true]
    omega
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    have h2 : ((totalAmount - (totalAmount * royaltyBps) / bpsDenom) * treasuryBps) / bpsDenom ≤
        totalAmount - (totalAmount * royaltyBps) / bpsDenom :=
      mul_div_le_of_le hDenom hTreas
    omega

theorem dregg_payment_zero_treasury_and_full_worker
    {bpsDenom totalAmount treasuryBps : Nat} :
    let s := computePaymentSplit bpsDenom totalAmount true treasuryBps 0
    s.treasuryPayout = 0 ∧ s.creatorRoyalty = 0 ∧ s.workerPayout = totalAmount := by
  simp [computePaymentSplit]

structure SlashSplit where
  slashTotal : Nat
  challengerBounty : Nat
  treasuryCut : Nat
  deriving DecidableEq, Repr

def computeSlashSplit (bpsDenom finderBps totalAtRisk slashBps : Nat) : Option SlashSplit :=
  if bpsDenom = 0 ∨ slashBps = 0 ∨ bpsDenom < slashBps ∨ bpsDenom < finderBps then none
  else
    let slashTotal := (totalAtRisk * slashBps) / bpsDenom
    let bounty := (slashTotal * finderBps) / bpsDenom
    some {
      slashTotal := slashTotal
      challengerBounty := bounty
      treasuryCut := slashTotal - bounty }

theorem slash_split_rejects_zero_bps (bpsDenom finderBps totalAtRisk : Nat) :
    computeSlashSplit bpsDenom finderBps totalAtRisk 0 = none := by
  simp [computeSlashSplit]

theorem slash_split_conserves_bond
    {bpsDenom finderBps totalAtRisk slashBps : Nat}
    (hDenom : 0 < bpsDenom) (hPos : 0 < slashBps)
    (hBps : slashBps ≤ bpsDenom) (hFinder : finderBps ≤ bpsDenom) :
    ∃ s, computeSlashSplit bpsDenom finderBps totalAtRisk slashBps = some s ∧
      s.challengerBounty + s.treasuryCut = s.slashTotal ∧ s.slashTotal ≤ totalAtRisk := by
  have hCond : ¬ (bpsDenom = 0 ∨ slashBps = 0 ∨ bpsDenom < slashBps ∨ bpsDenom < finderBps) := by omega
  let slashTotal := (totalAtRisk * slashBps) / bpsDenom
  let bounty := (slashTotal * finderBps) / bpsDenom
  let s : SlashSplit := { slashTotal := slashTotal, challengerBounty := bounty, treasuryCut := slashTotal - bounty }
  have hLe : slashTotal ≤ totalAtRisk := mul_div_le_of_le hDenom hBps
  have hB : bounty ≤ slashTotal := mul_div_le_of_le hDenom hFinder
  refine ⟨s, ?_, ?_, hLe⟩
  · simp [computeSlashSplit, hCond, s, slashTotal, bounty]
  · dsimp only [s]; omega

/-! ## 3. Disputes, unbonding and withdrawal -/

def mayWithdrawBond (b : OperatorBond) (slot : UInt64) : Bool :=
  (b.unbondingAmount != 0) &&
  (b.activeChallenges == 0) &&
  (b.activeDisputes == 0) &&
  (slot ≥ b.unbondReadySlot) &&
  (slot ≥ b.withdrawLockedUntilSlot)

def lockBondForDispute (b : OperatorBond) (deadline : UInt64) : Option OperatorBond :=
  if b.activeDisputes == 0xffffffff then none
  else some { b with
    activeDisputes := b.activeDisputes + 1
    withdrawLockedUntilSlot := max b.withdrawLockedUntilSlot deadline }

theorem dispute_lock_blocks_withdrawal (b b' : OperatorBond) (deadline slot : UInt64)
    (hLock : lockBondForDispute b deadline = some b') :
    mayWithdrawBond b' slot = false := by
  unfold lockBondForDispute at hLock
  split at hLock
  · contradiction
  · next hNotMax =>
    cases hLock
    unfold mayWithdrawBond
    have hNe : b.activeDisputes ≠ 0xffffffff := by
      intro hEq
      apply hNotMax
      rw [hEq]
      rfl
    have hPos : b.activeDisputes + 1 ≠ 0 := uint32_add_one_ne_zero hNe
    have hBeq : (b.activeDisputes + 1 == 0) = false := beq_false_of_ne hPos
    simp [hBeq]

/-! ### The bond over time

`REQUEST_UNBOND`, `WITHDRAW_UNBOND`, `OPEN_BOND_DISPUTE`, `RELEASE_BOND_DISPUTE` and
`SETTLE_BOND_SLASH` as one transition system over the bond's fields and the slot, under one
configuration. A refused instruction leaves the state as it was. A release is allowed at any slot
here, where the program also asks for an exoneration or a passed deadline, so the theorems cover
more runs than the program has. -/

/-- `window`: slots a receipt stays challengeable. `court`: the longest case. `unbondSlots`: the
configured unbonding delay. `delay`: the slots `REQUEST_UNBOND` puts before a withdrawal. -/
structure BondParams where
  window : Nat
  court : Nat
  safety : Nat
  unbondSlots : Nat
  delay : Nat

/-- The delay `handle_request_unbond` uses: the configured one, never below
`ProtocolConfig::min_required_unbond_slots`. -/
def unbondDelay (window court safety minUnbond unbondSlots : Nat) : Nat :=
  max unbondSlots (max (window + court + safety) minUnbond)

theorem le_unbondDelay (window court safety minUnbond unbondSlots : Nat) :
    window + court + safety ≤ unbondDelay window court safety minUnbond unbondSlots := by
  unfold unbondDelay; omega

/-- The slot and the fields of `OperatorBond` these instructions touch. `withdrawn` is the stake
`WITHDRAW_UNBOND` has paid out. -/
structure BondState where
  slot : Nat
  bonded : Nat
  unbonding : Nat
  requestedSlot : Nat
  readySlot : Nat
  lockedUntil : Nat
  activeDisputes : Nat
  withdrawn : Nat
  deriving DecidableEq, Repr

inductive BondAction where
  | advance (slots : Nat)
  | deposit (amount : Nat)
  | requestUnbond (amount : Nat)
  | withdraw
  /-- A dispute of a receipt issued at slot `issued`. -/
  | openDispute (issued : Nat)
  | releaseDispute
  /-- A conviction: the case closes and `amount` is slashed, bonded stake first. -/
  | settleSlash (amount : Nat)
  deriving DecidableEq, Repr

/-- How many open disputes an action can close. -/
def BondAction.closes : BondAction → Nat
  | .releaseDispute | .settleSlash _ => 1
  | _ => 0

/-- What `WITHDRAW_UNBOND` asks (`mayWithdrawBond`; no instruction sets `active_challenges`). -/
abbrev BondState.Withdrawable (s : BondState) : Prop :=
  0 < s.unbonding ∧ s.activeDisputes = 0 ∧ s.readySlot ≤ s.slot ∧ s.lockedUntil ≤ s.slot

def stepBond (p : BondParams) (s : BondState) : BondAction → BondState
  | .advance n => { s with slot := s.slot + n }
  | .deposit a => { s with bonded := s.bonded + a }
  | .requestUnbond a =>
      if s.unbonding = 0 ∧ 0 < a ∧ a ≤ s.bonded then
        { s with bonded := s.bonded - a, unbonding := a,
                 requestedSlot := s.slot, readySlot := s.slot + p.delay }
      else s
  | .withdraw =>
      if s.Withdrawable then
        { s with unbonding := 0, requestedSlot := 0, readySlot := 0,
                 withdrawn := s.withdrawn + s.unbonding }
      else s
  | .openDispute issued =>
      if s.slot ≤ issued + p.window then
        { s with
          activeDisputes := s.activeDisputes + 1
          lockedUntil := max s.lockedUntil (s.slot + p.court)
          readySlot := if 0 < s.unbonding ∧ s.requestedSlot < issued
            then max s.readySlot (issued + p.unbondSlots) else s.readySlot }
      else s
  | .releaseDispute =>
      if 0 < s.activeDisputes then { s with activeDisputes := s.activeDisputes - 1 } else s
  | .settleSlash a =>
      if 0 < s.activeDisputes then
        let left := s.unbonding - (a - min a s.bonded)
        { s with
          activeDisputes := s.activeDisputes - 1
          bonded := s.bonded - min a s.bonded
          unbonding := left
          requestedSlot := if left = 0 then 0 else s.requestedSlot
          readySlot := if left = 0 then 0 else s.readySlot }
      else s

def runBond (p : BondParams) : BondState → List BondAction → BondState
  | s, [] => s
  | s, a :: rest => runBond p (stepBond p s a) rest

theorem stepBond_disputes (p : BondParams) (s : BondState) (a : BondAction) :
    s.activeDisputes ≤ (stepBond p s a).activeDisputes + a.closes := by
  cases a <;> simp only [stepBond, BondAction.closes] <;> (try split) <;> simp <;> omega

theorem stepBond_withdrawn (p : BondParams) (s : BondState) (a : BondAction)
    (h : 0 < s.activeDisputes) : (stepBond p s a).withdrawn = s.withdrawn := by
  cases a <;> simp only [stepBond] <;> (try split) <;> first | rfl | (rename_i hw; omega)

/-- No stake is withdrawn while a dispute is open: a run that closes fewer disputes than were open
when it started pays out nothing, whatever else it does. -/
theorem no_withdrawal_while_disputed (p : BondParams) :
    ∀ (run : List BondAction) (s : BondState),
      (run.map BondAction.closes).sum < s.activeDisputes →
      (runBond p s run).withdrawn = s.withdrawn
  | [], _, _ => rfl
  | a :: rest, s, h => by
    simp only [List.map_cons, List.sum_cons] at h
    have hd := stepBond_disputes p s a
    have hw := stepBond_withdrawn p s a (by omega)
    have ih := no_withdrawal_while_disputed p rest (stepBond p s a) (by omega)
    simp only [runBond]
    rw [ih, hw]

/-- Pending stake waits the full delay from its request. -/
def BondState.Delayed (p : BondParams) (s : BondState) : Prop :=
  0 < s.unbonding → s.requestedSlot + p.delay ≤ s.readySlot

theorem stepBond_delayed (p : BondParams) (s : BondState) (a : BondAction) (h : s.Delayed p) :
    (stepBond p s a).Delayed p := by
  unfold BondState.Delayed at h ⊢
  cases a with
  | advance | deposit => exact h
  | requestUnbond a =>
    simp only [stepBond]; split
    · exact fun _ => Nat.le_refl _
    · exact h
  | withdraw =>
    simp only [stepBond]; split
    · exact fun h0 => absurd h0 (Nat.lt_irrefl 0)
    · exact h
  | openDispute issued =>
    simp only [stepBond]; split
    · intro hu
      have := h hu
      dsimp only
      split <;> omega
    · exact h
  | releaseDispute => simp only [stepBond]; split <;> exact h
  | settleSlash a =>
    simp only [stepBond]; split
    · intro hu
      dsimp only at hu ⊢
      have hne : ¬ s.unbonding - (a - min a s.bonded) = 0 := by omega
      rw [ite_eq_right hne, ite_eq_right hne]
      exact h (by omega)
    · exact h

theorem runBond_delayed (p : BondParams) :
    ∀ (run : List BondAction) (s : BondState), s.Delayed p → (runBond p s run).Delayed p
  | [], _, h => h
  | a :: rest, s, h => runBond_delayed p rest _ (stepBond_delayed p s a h)

/-- When stake can leave, every dispute that could reach it is over: for a receipt issued no later
than the unbond request, any slot `opened` in its window and any verdict within `court` slots of
that lie at least `safety` slots in the past. The run starts from any state with nothing unbonding. -/
theorem withdrawal_after_every_verdict (p : BondParams)
    (hDelay : p.window + p.court + p.safety ≤ p.delay)
    (s₀ : BondState) (h₀ : s₀.unbonding = 0) (run : List BondAction)
    (hW : (runBond p s₀ run).Withdrawable)
    {issued opened verdict : Nat} (hIssued : issued ≤ (runBond p s₀ run).requestedSlot)
    (hOpened : opened ≤ issued + p.window) (hVerdict : verdict ≤ opened + p.court) :
    verdict + p.safety ≤ (runBond p s₀ run).slot := by
  have hd := runBond_delayed p run s₀ (fun h => by omega) hW.1
  have := hW.2.2.1
  omega

theorem stepBond_lock (p : BondParams) (s : BondState) (a : BondAction) :
    s.lockedUntil ≤ (stepBond p s a).lockedUntil := by
  cases a <;> simp only [stepBond] <;> (try split) <;> simp <;> omega

theorem runBond_lock (p : BondParams) :
    ∀ (run : List BondAction) (s : BondState), s.lockedUntil ≤ (runBond p s run).lockedUntil
  | [], _ => Nat.le_refl _
  | a :: rest, s => Nat.le_trans (stepBond_lock p s a) (runBond_lock p rest _)

/-- An accepted dispute holds the stake for a full court window, even if it is closed early and
whenever its receipt was issued. -/
theorem withdrawal_after_court_window (p : BondParams) (s : BondState) (issued : Nat)
    (hTimely : s.slot ≤ issued + p.window) (run : List BondAction)
    (hW : (runBond p (stepBond p s (.openDispute issued)) run).Withdrawable) :
    s.slot + p.court ≤ (runBond p (stepBond p s (.openDispute issued)) run).slot := by
  have hl := runBond_lock p run (stepBond p s (.openDispute issued))
  have ho : s.slot + p.court ≤ (stepBond p s (.openDispute issued)).lockedUntil := by
    simp only [stepBond]
    rw [ite_eq_left hTimely]
    exact Nat.le_max_right _ _
  have := hW.2.2.2
  omega

/-- Read the timing and stake fields of the wire bond at the current
slot. Total paid is tracked separately by the history. -/
def OperatorBond.atSlot (b : OperatorBond) (slot : UInt64) (paid : Nat) : BondState :=
  ⟨slot.toNat, b.bondedAmount.toNat, b.unbondingAmount.toNat, b.unbondRequestedSlot.toNat,
    b.unbondReadySlot.toNat, b.withdrawLockedUntilSlot.toNat, b.activeDisputes.toNat, paid⟩

theorem withdrawable_of_wire {b : OperatorBond} {slot : UInt64} (paid : Nat)
    (ok : mayWithdrawBond b slot = true) : (b.atSlot slot paid).Withdrawable := by
  simp only [mayWithdrawBond, Bool.and_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨amount, _⟩, disputes⟩, ready⟩, unlock⟩ := ok
  have positive : 0 < b.unbondingAmount.toNat :=
    Nat.pos_of_ne_zero fun h => amount (UInt64.toNat_inj.mp h)
  exact ⟨positive, congrArg UInt32.toNat disputes, UInt64.le_iff_toNat_le.mp ready,
    UInt64.le_iff_toNat_le.mp unlock⟩

/-- Link the deployed guard to the history's delay theorem and the
actual increase in withdrawn stake. -/
theorem wire_withdrawal (p : BondParams) (hDelay : p.window + p.court + p.safety ≤ p.delay)
    (s₀ : BondState) (h₀ : s₀.unbonding = 0) (run : List BondAction)
    {b : OperatorBond} {slot : UInt64} {paid : Nat}
    (read : runBond p s₀ run = b.atSlot slot paid) (ok : mayWithdrawBond b slot = true)
    {issued opened verdict : Nat} (hIssued : issued ≤ b.unbondRequestedSlot.toNat)
    (hOpened : opened ≤ issued + p.window) (hVerdict : verdict ≤ opened + p.court) :
    verdict + p.safety ≤ slot.toNat ∧
    (stepBond p (runBond p s₀ run) .withdraw).withdrawn = paid + b.unbondingAmount.toNat := by
  have hw := withdrawable_of_wire paid ok
  have late := withdrawal_after_every_verdict p hDelay s₀ h₀ run (by rw [read]; exact hw)
    (by rw [read]; exact hIssued) hOpened hVerdict
  rw [read] at late ⊢
  rw [stepBond, ite_eq_left hw]
  exact ⟨late, rfl⟩

/-- A withdrawal that actually paid after a timely dispute also respects
the full court window, even if the dispute closed early. -/
theorem paid_after_court_window (p : BondParams) (s : BondState) (issued : Nat)
    (timely : s.slot ≤ issued + p.window) (run : List BondAction)
    (paid : let t := runBond p (stepBond p s (.openDispute issued)) run
            t.withdrawn < (stepBond p t .withdraw).withdrawn) :
    s.slot + p.court ≤ (runBond p (stepBond p s (.openDispute issued)) run).slot := by
  apply withdrawal_after_court_window p s issued timely run
  let t := runBond p (stepBond p s (.openDispute issued)) run
  change t.withdrawn < (stepBond p t .withdraw).withdrawn at paid
  rw [stepBond] at paid
  split at paid
  · assumption
  · exact False.elim (Nat.lt_irrefl _ paid)

/-- A delay no longer than the window is too short: the operator withdraws everything and a dispute
of a receipt issued at the request is still accepted, over an empty bond. -/
theorem short_delay_empties_bond (p : BondParams) (hShort : p.delay ≤ p.window)
    (slot stake : Nat) (hStake : 0 < stake) :
    let s := runBond p ⟨slot, stake, 0, 0, 0, 0, 0, 0⟩
      [.requestUnbond stake, .advance p.window, .withdraw, .openDispute slot]
    s.activeDisputes = 1 ∧ s.bonded = 0 ∧ s.unbonding = 0 ∧ s.withdrawn = stake := by
  simp [runBond, stepBond, BondState.Withdrawable, hStake, hShort]

/-! ## 4. Sybil-Capped Reputation Weight Monotonicity & `4x` Ceiling -/

/-- Exact integer square root `floor(sqrt(n))` matching Rust `u64::isqrt`. -/
def isqrtAux : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => if (k + 1) * (k + 1) ≤ n then k + 1 else isqrtAux k n

def isqrt (n : Nat) : Nat := isqrtAux n n

theorem isqrtAux_le_mono : ∀ (k a b : Nat), a ≤ b → isqrtAux k a ≤ isqrtAux k b
  | 0, _, _, _ => Nat.le_refl 0
  | k + 1, a, b, h => by
    unfold isqrtAux
    split
    next ha =>
      have hb : (k + 1) * (k + 1) ≤ b := Nat.le_trans ha h
      rw [ite_eq_left hb]
      exact Nat.le_refl _
    next ha =>
      split
      next hb =>
        have hLe : isqrtAux k a ≤ k := by
          clear ha hb h b
          induction k with
          | zero => simp [isqrtAux]
          | succ m ihm =>
            unfold isqrtAux
            split
            · exact Nat.le_refl _
            · omega
        omega
      next => exact isqrtAux_le_mono k a b h

theorem isqrtAux_eq_of_gt : ∀ (k n : Nat), n < k → isqrtAux k n = isqrtAux n n
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | k + 1, n, h => by
    conv => lhs; unfold isqrtAux
    have hGt : ¬ (k + 1) * (k + 1) ≤ n := by
      have : k + 1 ≤ (k + 1) * (k + 1) := Nat.le_mul_self (k + 1)
      omega
    rw [ite_eq_right hGt]
    by_cases hEq : k = n
    · rw [hEq]
    · exact isqrtAux_eq_of_gt k n (by omega)

theorem isqrt_mono {a b : Nat} (h : a ≤ b) : isqrt a ≤ isqrt b := by
  unfold isqrt
  by_cases hEq : a = b
  · rw [hEq]; exact Nat.le_refl _
  · have hA : isqrtAux b a = isqrtAux a a := isqrtAux_eq_of_gt b a (by omega)
    rw [← hA]
    exact isqrtAux_le_mono b a b h

def cleanFactor (maxClean epochsClean : Nat) : Nat :=
  isqrt (min epochsClean maxClean + 1)

def reputationWeight (maxBondCap maxClean bond epochsClean : Nat) : Nat :=
  min bond maxBondCap * cleanFactor maxClean epochsClean

theorem reputation_weight_monotone_in_bond
    {maxBondCap maxClean b1 b2 epochs : Nat} (h : b1 ≤ b2) :
    reputationWeight maxBondCap maxClean b1 epochs ≤
      reputationWeight maxBondCap maxClean b2 epochs := by
  unfold reputationWeight
  apply Nat.mul_le_mul_right
  omega

theorem reputation_weight_monotone_in_epochs
    {maxBondCap maxClean bond e1 e2 : Nat} (h : e1 ≤ e2) :
    reputationWeight maxBondCap maxClean bond e1 ≤
      reputationWeight maxBondCap maxClean bond e2 := by
  unfold reputationWeight cleanFactor
  apply Nat.mul_le_mul_left
  exact isqrt_mono (by omega)

theorem reputation_weight_capped_by_sqrt
    {maxBondCap maxClean bond epochs : Nat} :
    reputationWeight maxBondCap maxClean bond epochs ≤
      maxBondCap * isqrt (maxClean + 1) := by
  unfold reputationWeight cleanFactor
  have h1 : min bond maxBondCap ≤ maxBondCap := Nat.min_le_right _ _
  have h2 : isqrt (min epochs maxClean + 1) ≤ isqrt (maxClean + 1) :=
    isqrt_mono (by omega)
  exact Nat.mul_le_mul h1 h2

/-! ## 5. Instantiation with Deployed Protocol Parameters -/

def deployedBpsDenom : Nat := 10000
def deployedTreasuryBps : Nat := 1500
def deployedSlashBps : Nat := 5000
def deployedSlashFinderBps : Nat := 1000
def deployedMaxRoyaltyBps : Nat := 2500
def deployedMaxCleanEpochs : Nat := 15
def deployedMaxBondCap : Nat := 100000000000

/-- `DEFAULT_DISPUTE_OPEN_SLOTS`, `COURT_WINDOW_SLOTS`, `UNBOND_SAFETY_SLOTS` and a configured delay
of `MIN_UNBOND_SLOTS`, the smallest `INIT_CONFIG` accepts at this window. -/
def deployedBondParams : BondParams where
  window := 14400
  court := 4 * 4320 + 5 * 4320 + 150
  safety := 6000
  unbondSlots := 59430
  delay := unbondDelay 14400 (4 * 4320 + 5 * 4320 + 150) 6000 59430 59430

theorem deployed_delay_covers_court :
    deployedBondParams.window + deployedBondParams.court + deployedBondParams.safety ≤
      deployedBondParams.delay := by decide

theorem deployed_payment_split_conserves (amount : Nat) (isDregg : Bool) (royalty : Nat)
    (hRoy : royalty ≤ deployedMaxRoyaltyBps) :
    (computePaymentSplit deployedBpsDenom amount isDregg deployedTreasuryBps royalty).totalSum =
      amount :=
  payment_split_conserves_total isDregg (by decide) (by unfold deployedMaxRoyaltyBps deployedBpsDenom at *; omega) (by decide)

theorem deployed_slash_conserves (totalAtRisk : Nat) :
    ∃ s, computeSlashSplit deployedBpsDenom deployedSlashFinderBps totalAtRisk deployedSlashBps = some s ∧
      s.challengerBounty + s.treasuryCut = s.slashTotal ∧
      s.slashTotal ≤ totalAtRisk ∧
      s.challengerBounty * 9 ≤ s.treasuryCut := by
  obtain ⟨s, hEq, hSum, hLe⟩ := slash_split_conserves_bond
    (bpsDenom := deployedBpsDenom) (finderBps := deployedSlashFinderBps)
    (totalAtRisk := totalAtRisk) (slashBps := deployedSlashBps)
    (by decide) (by decide) (by decide) (by decide)
  refine ⟨s, hEq, hSum, hLe, ?_⟩
  have hB : s.challengerBounty = (s.slashTotal * 1000) / 10000 := by
    unfold computeSlashSplit deployedBpsDenom deployedSlashFinderBps deployedSlashBps at hEq
    simp only [Nat.reduceEqDiff, Nat.reduceLT, or_self, ↓reduceIte, Option.some.injEq] at hEq
    subst hEq; rfl
  omega

theorem deployed_reputation_capped_4x (bond epochs : Nat) :
    reputationWeight deployedMaxBondCap deployedMaxCleanEpochs bond epochs ≤
      4 * deployedMaxBondCap := by
  have h := reputation_weight_capped_by_sqrt
    (maxBondCap := deployedMaxBondCap) (maxClean := deployedMaxCleanEpochs)
    (bond := bond) (epochs := epochs)
  have hSqrt : isqrt (deployedMaxCleanEpochs + 1) = 4 := by decide
  rw [hSqrt] at h
  omega

/-! ## 6. No-Wash Law for `0%`-Fee `$DREGG` Tabs

`CLAIM_PQ_TAB_TICKS` proves the payer consented to pay, which is fee-for-service payment and
nothing more: when payer and operator are one entity (a sockpuppet), the preimages are revealed
to itself and no inference need run. `DRGTAB01` mints nothing on a claim, so such a loop only
moves the entity's own money. Any reward later attached to settled tab volume (emission,
routing or reputation credit) must therefore be capped by what the protocol irreversibly took
from the tab (`RewardCapped`): then every self-dealt loop loses at least the claim transaction
fee (`zero_fee_tab_self_deal_nonpositive_roi`), and on a `$DREGG` tab, where the treasury cut is
`0`, the capped reward is `0` (`dregg_tab_capped_reward_zero`). Without the cap, any reward above
the transaction fee on a `0%`-fee, `0%`-royalty tab is a profitable wash trade with zero compute
(`uncapped_zero_fee_reward_admits_wash_trade`). -/

/-- Net result of one self-dealt tab for an entity that is both payer and operator: it pays
`amount`, receives the worker payout, receives the royalty when it also owns the model, receives
`reward` of credit, and pays the claim transaction fee and whatever compute it runs. -/
def selfDealProfit (split : PaymentSplit) (amount : Nat) (ownsModel : Bool)
    (reward txFee compute : Nat) : Int :=
  (split.workerPayout : Int) + (if ownsModel then (split.creatorRoyalty : Int) else 0) +
    (reward : Int) - (amount : Int) - (txFee : Int) - (compute : Int)

/-- The fee-burn cap: credit attached to a settled tab never exceeds what the protocol captured. -/
def RewardCapped (split : PaymentSplit) (reward : Nat) : Prop := reward ≤ split.treasuryPayout

/-- **No-wash law.** Under the fee-burn cap, a self-dealt tab of any amount, in any currency,
with any royalty, whether or not the entity owns the model and whatever compute it runs (none
at all included), loses at least the claim transaction fee. -/
theorem zero_fee_tab_self_deal_nonpositive_roi
    {bpsDenom amount treasuryBps royaltyBps : Nat} (isDregg ownsModel : Bool)
    (reward txFee compute : Nat)
    (hDenom : 0 < bpsDenom) (hRoy : royaltyBps ≤ bpsDenom) (hTreas : treasuryBps ≤ bpsDenom)
    (hcap : RewardCapped (computePaymentSplit bpsDenom amount isDregg treasuryBps royaltyBps)
      reward) :
    selfDealProfit (computePaymentSplit bpsDenom amount isDregg treasuryBps royaltyBps) amount
      ownsModel reward txFee compute ≤ -(txFee : Int) := by
  have hsum := payment_split_conserves_total (totalAmount := amount) isDregg hDenom hRoy hTreas
  unfold PaymentSplit.totalSum at hsum
  unfold RewardCapped at hcap
  unfold selfDealProfit
  generalize computePaymentSplit bpsDenom amount isDregg treasuryBps royaltyBps = s at hsum hcap ⊢
  cases ownsModel <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

/-- With a positive transaction fee the loss is strict. -/
theorem zero_fee_tab_self_deal_strictly_negative
    {bpsDenom amount treasuryBps royaltyBps : Nat} (isDregg ownsModel : Bool)
    (reward txFee compute : Nat)
    (hDenom : 0 < bpsDenom) (hRoy : royaltyBps ≤ bpsDenom) (hTreas : treasuryBps ≤ bpsDenom)
    (hcap : RewardCapped (computePaymentSplit bpsDenom amount isDregg treasuryBps royaltyBps)
      reward) (hfee : 0 < txFee) :
    selfDealProfit (computePaymentSplit bpsDenom amount isDregg treasuryBps royaltyBps) amount
      ownsModel reward txFee compute < 0 := by
  have := zero_fee_tab_self_deal_nonpositive_roi isDregg ownsModel reward txFee compute
    hDenom hRoy hTreas hcap
  omega

/-- On a `$DREGG` tab the treasury takes nothing, so the capped reward is `0`. -/
theorem dregg_tab_capped_reward_zero {bpsDenom amount treasuryBps royaltyBps reward : Nat}
    (hcap : RewardCapped (computePaymentSplit bpsDenom amount true treasuryBps royaltyBps)
      reward) : reward = 0 := by
  unfold RewardCapped computePaymentSplit at hcap
  simp only [ite_true] at hcap
  omega

/-- **Without the cap the `0%`-fee tab is a wash-trading machine.** On a `$DREGG` tab with `0%`
royalty, any reward above the transaction fee makes a self-dealt loop of any amount profitable
with zero compute, and that reward is not capped. -/
theorem uncapped_zero_fee_reward_admits_wash_trade (bpsDenom amount treasuryBps : Nat)
    (reward txFee : Nat) (h : txFee < reward) :
    0 < selfDealProfit (computePaymentSplit bpsDenom amount true treasuryBps 0) amount false
        reward txFee 0 ∧
      ¬ RewardCapped (computePaymentSplit bpsDenom amount true treasuryBps 0) reward := by
  unfold selfDealProfit RewardCapped computePaymentSplit
  simp only [Nat.mul_zero, Nat.zero_div, Nat.sub_zero, Bool.false_eq_true, ↓reduceIte]
  omega

/-- The deployed split: a self-dealt tab under the cap loses at least the transaction fee. -/
theorem deployed_self_deal_nonpositive_roi (amount royalty reward txFee compute : Nat)
    (isDregg ownsModel : Bool) (hRoy : royalty ≤ deployedMaxRoyaltyBps)
    (hcap : RewardCapped
      (computePaymentSplit deployedBpsDenom amount isDregg deployedTreasuryBps royalty) reward) :
    selfDealProfit (computePaymentSplit deployedBpsDenom amount isDregg deployedTreasuryBps royalty)
      amount ownsModel reward txFee compute ≤ -(txFee : Int) :=
  zero_fee_tab_self_deal_nonpositive_roi isDregg ownsModel reward txFee compute (by decide)
    (by unfold deployedMaxRoyaltyBps deployedBpsDenom at *; omega) (by decide) hcap

/-! ## 7. Multi-Asset `DRGPOOL5` Vault Solvency & Atomic Rolling Partial-Fill Flash Settlement

Models `crates/dreggference-wire/src/{pool5.rs, coreceipt_flash.rs}` and
`crates/dreggference-program/src/coreceipt_flash.rs` as they were at revision `30062aeaf`. The flash instructions
(opcodes 99 and 100) and `FlashFillLock` were removed after it, so points 3 and 5 describe no current instruction:
1. Exact packed wire lengths for `Pool5State` (`10,128 B ≤ 10,240 B`, with 8 32-byte digests
   including `payword_vk_digest`, `joinsplit_vk_digest` and `association_vk_digest`), `Pool5AssetVault` (`DRGPVLT5`, `104 B`),
   and blinded `FlashFillLock` (`DRGFLSH1`, `304 B`).
2. Per-asset multi-asset vault solvency (`pool5_vault_solvency_preserved`):
   `liability_after ≤ actual_vault_balance_after` and `liability + totalOutflow = totalInflow`
   preserved across arbitrary sequences of deposits, `2-in / 3-out` private spends/withdrawals,
   and rolling partial-fill flash-settlement transactions (`sold_amount + rem_after = rem_before`).
3. Sysvar-enforced atomic flash-lock settlement (`flash_lock_atomicity_no_unsettled_exit`):
   any transaction executing `FLASH_BEGIN_CORECEIPT_FILL` without a matching later same-tx
   `FLASH_SETTLE_CORECEIPT_FILL` (checked against the Solana Instructions sysvar) traps and
   commits zero state transition; every committed transaction starting with zero active locks
   closes every opened `FlashFillLock`.
4. Exact rolling partial-fill conservation & ceiling-division non-leakage
   (`rolling_partial_fill_conserves_order`, `rolling_partial_fill_no_rounding_loss`).
5. Negative falsifiability teeth: over-withdrawal rejection, partial-fill underpayment abort
   (e.g. delivering `499 < 500`), overfill rejection, and unpaired `FLASH_BEGIN` trap. -/

/-- Packed field-size sum of `Pool5State` matching `dreggference-wire/src/pool5.rs::pool5_off`
    (`disc` + 7 32B digests [`pool_id`, `cluster_genesis`, `verifier_program`, `spend_vk_digest`,
    `coreceipt_fill_vk_digest`, `payword_vk_digest`, `joinsplit_vk_digest`] + `depth`/`bump`/
    `min_security_tier`/`reserved` + `next_leaf_index` + `frontier` + `recent_roots` +
    `checkpoint_roots` + `association_vk_digest` = `10,128 B`). -/
def pool5StatePackedLen : Nat :=
  8 + 32 * 7 + 1 + 1 + 1 + 1 + 4 + 12 * 96 + 208 * 32 + 64 * 32 + 32

/-- Exact wire sizes of `Pool5State` (`10,128 B ≤ 10,240 B`), `Pool5AssetVault` (`104 B`), and
    blinded `FlashFillLock` (`304 B`, no cleartext `proceeds_salt`), matching
    `dreggference-wire/src/{pool5.rs, coreceipt_flash.rs}`. -/
theorem pool5_wire_lengths_exact :
    (pool5StatePackedLen = 10128 ∧ pool5StatePackedLen ≤ 10240) ∧
    (8 + 32 + 32 + 8 + 8 + 8 + 1 + 1 + 1 + 5 = 104) ∧
    (8 + 32 * 5 + 8 * 4 + 32 * 3 + 1 + 7 = 304) := by
  decide

/-- Per-asset `DRGPVLT5` vault accounting paired with actual token/SOL balance above rent-exempt floor. -/
structure Pool5AssetLedger where
  liability : Nat
  actualBalance : Nat
  totalInflow : Nat
  totalOutflow : Nat
  deriving DecidableEq, Repr

def Pool5AssetLedger.empty : Pool5AssetLedger :=
  { liability := 0, actualBalance := 0, totalInflow := 0, totalOutflow := 0 }

/-- Ephemeral `DRGFLSH1` flash-fill lock PDA created by `FLASH_BEGIN_CORECEIPT_FILL` and closed by
    `FLASH_SETTLE_CORECEIPT_FILL` in the same atomic transaction. -/
structure FlashLockEntry where
  lockId : Digest32
  nullifier : Digest32
  sellMint : Digest32
  buyMint : Digest32
  remBefore : Nat
  soldAmount : Nat
  remAfter : Nat
  minBuyRequired : Nat
  deriving DecidableEq

/-- Multi-asset `DRGPOOL5` on-chain vault system, active ephemeral flash locks, and spent nullifiers. -/
structure Pool5System where
  vault : Digest32 → Pool5AssetLedger
  activeLocks : List FlashLockEntry
  spentNullifiers : List Digest32

def Pool5System.init : Pool5System where
  vault := fun _ => Pool5AssetLedger.empty
  activeLocks := []
  spentNullifiers := []

def Pool5System.setVault (st : Pool5System) (m : Digest32) (v : Pool5AssetLedger) : Pool5System :=
  { st with vault := fun k => if k = m then v else st.vault k }

/-- Multi-asset vault solvency invariant: every asset vault holds actual token/lamport reserves
    covering its full shielded liability, and cumulative accounting balances exactly. -/
def Pool5Solvent (st : Pool5System) : Prop :=
  ∀ m, (st.vault m).liability ≤ (st.vault m).actualBalance ∧
       (st.vault m).liability + (st.vault m).totalOutflow = (st.vault m).totalInflow

theorem pool5System_init_solvent : Pool5Solvent Pool5System.init := by
  intro m
  simp [Pool5System.init, Pool5AssetLedger.empty]

/-- Instruction kind exposed via the Solana Instructions sysvar (`verify_atomic_settle_present`). -/
inductive Pool5IxKind where
  | deposit
  | spend
  | flashBegin (lockId : Digest32)
  | flashSettle (lockId : Digest32)
  | externalSwap
  deriving DecidableEq

/-- Transaction instructions acting on the `DRGPOOL5` multi-asset vault system. -/
inductive Pool5TxIx where
  | deposit (mint : Digest32) (amount actualIn : Nat)
  | spend (txAsset : Digest32) (eff0 eff1 o0 o1 o2 pubOut : Nat)
  | flashBegin (lock : FlashLockEntry)
  | flashSettle (lockId : Digest32) (buyDelivered actualBuyIn : Nat)
  | externalSwap

def Pool5TxIx.kind : Pool5TxIx → Pool5IxKind
  | .deposit _ _ _ => .deposit
  | .spend _ _ _ _ _ _ _ => .spend
  | .flashBegin lock => .flashBegin lock.lockId
  | .flashSettle lockId _ _ => .flashSettle lockId
  | .externalSwap => .externalSwap

/-- Instructions-sysvar scan (`verify_atomic_settle_present`): true iff a later instruction in the
    same transaction executes `FLASH_SETTLE_CORECEIPT_FILL` targeting `lockId`. -/
def hasMatchingSettleAfter (sysvar : List Pool5IxKind) (curIdx : Nat) (lockId : Digest32) : Bool :=
  (sysvar.drop (curIdx + 1)).any fun k => decide (k = .flashSettle lockId)

/-- Single-instruction state transition of `DRGPOOL5` (`none` = on-chain program error / abort). -/
def stepPool5Ix (sysvar : List Pool5IxKind) (curIdx : Nat) (st : Pool5System) :
    Pool5TxIx → Option Pool5System
  | .deposit mint amount actualIn =>
      if 0 < amount ∧ amount ≤ actualIn then
        let v := st.vault mint
        let v' : Pool5AssetLedger := {
          liability := v.liability + amount
          actualBalance := v.actualBalance + actualIn
          totalInflow := v.totalInflow + amount
          totalOutflow := v.totalOutflow }
        some (st.setVault mint v')
      else none
  | .spend txAsset eff0 eff1 o0 o1 o2 pubOut =>
      let v := st.vault txAsset
      if eff0 + eff1 = o0 + o1 + o2 + pubOut ∧
         pubOut ≤ v.liability ∧
         pubOut ≤ v.actualBalance ∧
         v.liability - pubOut ≤ v.actualBalance - pubOut then
        let v' : Pool5AssetLedger := {
          liability := v.liability - pubOut
          actualBalance := v.actualBalance - pubOut
          totalInflow := v.totalInflow
          totalOutflow := v.totalOutflow + pubOut }
        some (st.setVault txAsset v')
      else none
  | .flashBegin lock =>
      let v := st.vault lock.sellMint
      if 0 < lock.soldAmount ∧
         lock.soldAmount + lock.remAfter = lock.remBefore ∧
         lock.sellMint ≠ lock.buyMint ∧
         lock.nullifier ∉ st.spentNullifiers ∧
         (∀ l ∈ st.activeLocks, l.lockId ≠ lock.lockId) ∧
         hasMatchingSettleAfter sysvar curIdx lock.lockId = true ∧
         lock.soldAmount ≤ v.liability ∧
         lock.soldAmount ≤ v.actualBalance ∧
         v.liability - lock.soldAmount ≤ v.actualBalance - lock.soldAmount then
        let v' : Pool5AssetLedger := {
          liability := v.liability - lock.soldAmount
          actualBalance := v.actualBalance - lock.soldAmount
          totalInflow := v.totalInflow
          totalOutflow := v.totalOutflow + lock.soldAmount }
        some { (st.setVault lock.sellMint v') with
          activeLocks := lock :: st.activeLocks
          spentNullifiers := lock.nullifier :: st.spentNullifiers }
      else none
  | .flashSettle lockId buyDelivered actualBuyIn =>
      match st.activeLocks.find? (fun l => decide (l.lockId = lockId)) with
      | none => none
      | some lock =>
          if 0 < buyDelivered ∧ lock.minBuyRequired ≤ buyDelivered ∧ buyDelivered ≤ actualBuyIn then
            let v := st.vault lock.buyMint
            let v' : Pool5AssetLedger := {
              liability := v.liability + buyDelivered
              actualBalance := v.actualBalance + actualBuyIn
              totalInflow := v.totalInflow + buyDelivered
              totalOutflow := v.totalOutflow }
            some { (st.setVault lock.buyMint v') with
              activeLocks := st.activeLocks.filter (fun l => !(decide (l.lockId = lockId))) }
          else none
  | .externalSwap => some st

/-- Sequential execution of a Solana transaction (`none` aborts and rolls back the entire tx). -/
def execPool5TxAux (sysvar : List Pool5IxKind) :
    Nat → Pool5System → List Pool5TxIx → Option Pool5System
  | _, st, [] => some st
  | idx, st, ix :: rest =>
      match stepPool5Ix sysvar idx st ix with
      | none => none
      | some st' => execPool5TxAux sysvar (idx + 1) st' rest

/-- Execute one atomic Solana transaction over `tx` with Instructions sysvar `tx.map Pool5TxIx.kind`. -/
def execPool5Tx (st : Pool5System) (tx : List Pool5TxIx) : Option Pool5System :=
  execPool5TxAux (tx.map Pool5TxIx.kind) 0 st tx

/-- Atomic Solana commit semantics: a trapping transaction commits zero state transition. -/
def applyPool5Tx (st : Pool5System) (tx : List Pool5TxIx) : Pool5System :=
  (execPool5Tx st tx).getD st

/-- Execute an arbitrary multi-transaction block/ledger trace. -/
def runPool5Txs : Pool5System → List (List Pool5TxIx) → Pool5System
  | st, [] => st
  | st, tx :: rest => runPool5Txs (applyPool5Tx st tx) rest

theorem stepPool5Ix_preserves_solvency {sysvar : List Pool5IxKind} {idx : Nat}
    {st st' : Pool5System} {ix : Pool5TxIx}
    (hSolv : Pool5Solvent st) (hStep : stepPool5Ix sysvar idx st ix = some st') :
    Pool5Solvent st' := by
  cases ix with
  | deposit mint amount actualIn =>
    dsimp only [stepPool5Ix] at hStep
    split at hStep
    · next hOk =>
      injection hStep with hEq; subst hEq
      intro m
      unfold Pool5System.setVault
      dsimp only
      by_cases hm : m = mint
      · subst hm; simp only [ite_true]
        have := hSolv m; omega
      · simp only [hm, ite_false]; exact hSolv m
    · cases hStep
  | spend txAsset eff0 eff1 o0 o1 o2 pubOut =>
    dsimp only [stepPool5Ix] at hStep
    split at hStep
    · next hOk =>
      injection hStep with hEq; subst hEq
      intro m
      unfold Pool5System.setVault
      dsimp only
      by_cases hm : m = txAsset
      · subst hm; simp only [ite_true]
        have := hSolv m; omega
      · simp only [hm, ite_false]; exact hSolv m
    · cases hStep
  | flashBegin lock =>
    dsimp only [stepPool5Ix] at hStep
    split at hStep
    · next hOk =>
      injection hStep with hEq; subst hEq
      intro m
      unfold Pool5System.setVault
      dsimp only
      by_cases hm : m = lock.sellMint
      · subst hm; simp only [ite_true]
        have := hSolv lock.sellMint; omega
      · simp only [hm, ite_false]; exact hSolv m
    · cases hStep
  | flashSettle lockId buyDelivered actualBuyIn =>
    dsimp only [stepPool5Ix] at hStep
    cases hf : st.activeLocks.find? (fun l => decide (l.lockId = lockId)) with
    | none => rw [hf] at hStep; cases hStep
    | some lock =>
      rw [hf] at hStep
      dsimp only at hStep
      split at hStep
      · next hOk =>
        injection hStep with hEq; subst hEq
        intro m
        unfold Pool5System.setVault
        dsimp only
        by_cases hm : m = lock.buyMint
        · subst hm; simp only [ite_true]
          have := hSolv lock.buyMint; omega
        · simp only [hm, ite_false]; exact hSolv m
      · cases hStep
  | externalSwap =>
    dsimp only [stepPool5Ix] at hStep
    injection hStep with hEq; subst hEq
    exact hSolv

theorem execPool5TxAux_preserves_solvency (sysvar : List Pool5IxKind) :
    ∀ (idx : Nat) (tx : List Pool5TxIx) {st st' : Pool5System},
      Pool5Solvent st → execPool5TxAux sysvar idx st tx = some st' → Pool5Solvent st'
  | _, [], _, _, hSolv, hExec => by
    unfold execPool5TxAux at hExec; injection hExec with hEq; subst hEq; exact hSolv
  | idx, ix :: rest, st, st', hSolv, hExec => by
    unfold execPool5TxAux at hExec
    cases hStep : stepPool5Ix sysvar idx st ix with
    | none => rw [hStep] at hExec; cases hExec
    | some st1 =>
      rw [hStep] at hExec
      exact execPool5TxAux_preserves_solvency sysvar (idx + 1) rest
        (stepPool5Ix_preserves_solvency hSolv hStep) hExec

/-- **`pool5_vault_solvency_preserved`:**
Across every arbitrary multi-transaction trace of `DRGPOOL5` deposits, `2-in / 3-out` private
spends/withdrawals, and atomic rolling partial-fill flash-settlement transactions
(`sold_amount + rem_after = rem_before`), every per-asset vault preserves
`liability_after ≤ actual_vault_balance_after` and `liability_after + totalOutflow_after = totalInflow_after`. -/
theorem pool5_vault_solvency_preserved (txs : List (List Pool5TxIx)) :
    ∀ {st : Pool5System}, Pool5Solvent st → Pool5Solvent (runPool5Txs st txs) := by
  induction txs with
  | nil => intro _ h; exact h
  | cons tx rest ih =>
    intro st hSolv
    unfold runPool5Txs applyPool5Tx
    cases hExec : execPool5Tx st tx with
    | none =>
      dsimp only [Option.getD]
      exact ih hSolv
    | some st' =>
      dsimp only [Option.getD]
      exact ih (execPool5TxAux_preserves_solvency (tx.map Pool5TxIx.kind) 0 tx hSolv hExec)

/-- Every open `FlashFillLock` in `locks` has a matching `FLASH_SETTLE` remaining in `rem`. -/
def LocksHavePendingSettle (rem : List Pool5TxIx) (locks : List FlashLockEntry) : Prop :=
  ∀ l ∈ locks, ∃ ix ∈ rem, ix.kind = .flashSettle l.lockId

private theorem stepPool5Ix_preserves_pending_settle
    {full : List Pool5TxIx} {idx : Nat} {ix : Pool5TxIx} {rest : List Pool5TxIx}
    {st st' : Pool5System}
    (hDrop : full.drop idx = ix :: rest)
    (hPend : LocksHavePendingSettle (ix :: rest) st.activeLocks)
    (hStep : stepPool5Ix (full.map Pool5TxIx.kind) idx st ix = some st') :
    LocksHavePendingSettle rest st'.activeLocks := by
  have hDropSucc : (full.map Pool5TxIx.kind).drop (idx + 1) = rest.map Pool5TxIx.kind := by
    rw [← List.map_drop]
    have h1 : full.drop (idx + 1) = (full.drop idx).drop 1 := by
      rw [List.drop_drop, Nat.add_comm]
    rw [h1, hDrop]
    rfl
  cases ix with
  | deposit mint amount actualIn =>
    dsimp only [stepPool5Ix] at hStep
    split at hStep
    · injection hStep with hEq; subst hEq
      intro l hl
      obtain ⟨ix', hmem, hkind⟩ := hPend l hl
      rcases List.mem_cons.1 hmem with rfl | hrest
      · cases hkind
      · exact ⟨ix', hrest, hkind⟩
    · cases hStep
  | spend txAsset eff0 eff1 o0 o1 o2 pubOut =>
    dsimp only [stepPool5Ix] at hStep
    split at hStep
    · injection hStep with hEq; subst hEq
      intro l hl
      obtain ⟨ix', hmem, hkind⟩ := hPend l hl
      rcases List.mem_cons.1 hmem with rfl | hrest
      · cases hkind
      · exact ⟨ix', hrest, hkind⟩
    · cases hStep
  | externalSwap =>
    dsimp only [stepPool5Ix] at hStep
    injection hStep with hEq; subst hEq
    intro l hl
    obtain ⟨ix', hmem, hkind⟩ := hPend l hl
    rcases List.mem_cons.1 hmem with rfl | hrest
    · cases hkind
    · exact ⟨ix', hrest, hkind⟩
  | flashBegin lock =>
    dsimp only [stepPool5Ix] at hStep
    split at hStep
    · next hOk =>
      injection hStep with hEq; subst hEq
      intro l hl
      rcases List.mem_cons.1 hl with rfl | hold
      · have hSys : hasMatchingSettleAfter (full.map Pool5TxIx.kind) idx l.lockId = true :=
          hOk.2.2.2.2.2.1
        unfold hasMatchingSettleAfter at hSys
        rw [hDropSucc, List.any_eq_true] at hSys
        obtain ⟨k, hkMem, hkEq⟩ := hSys
        obtain ⟨ix', hixRest, rfl⟩ := List.mem_map.1 hkMem
        exact ⟨ix', hixRest, of_decide_eq_true hkEq⟩
      · obtain ⟨ix', hmem, hkind⟩ := hPend l hold
        rcases List.mem_cons.1 hmem with rfl | hrest
        · cases hkind
        · exact ⟨ix', hrest, hkind⟩
    · cases hStep
  | flashSettle lockId buyDelivered actualBuyIn =>
    dsimp only [stepPool5Ix] at hStep
    cases hf : st.activeLocks.find? (fun l => decide (l.lockId = lockId)) with
    | none => rw [hf] at hStep; cases hStep
    | some lock =>
      rw [hf] at hStep; dsimp only at hStep
      split at hStep
      · injection hStep with hEq; subst hEq
        intro l hl
        have hFilt := List.mem_filter.1 hl
        have hNe : l.lockId ≠ lockId := by
          have hb := hFilt.2
          simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hb
          exact hb
        obtain ⟨ix', hmem, hkind⟩ := hPend l hFilt.1
        rcases List.mem_cons.1 hmem with rfl | hrest
        · simp only [Pool5TxIx.kind, Pool5IxKind.flashSettle.injEq] at hkind
          exact absurd hkind.symm hNe
        · exact ⟨ix', hrest, hkind⟩
      · cases hStep

private theorem execPool5TxAux_closes_all_locks (full : List Pool5TxIx) :
    ∀ (idx : Nat) (rem : List Pool5TxIx) {st st' : Pool5System},
      full.drop idx = rem →
      LocksHavePendingSettle rem st.activeLocks →
      execPool5TxAux (full.map Pool5TxIx.kind) idx st rem = some st' →
      st'.activeLocks = []
  | _, [], st, st', _, hPend, hExec => by
    unfold execPool5TxAux at hExec
    injection hExec with hEq; subst hEq
    cases hL : st.activeLocks with
    | nil => rfl
    | cons l ls =>
      obtain ⟨_, hmem, _⟩ := hPend l (by rw [hL]; exact List.mem_cons_self)
      cases hmem
  | idx, ix :: rest, st, st', hDrop, hPend, hExec => by
    unfold execPool5TxAux at hExec
    cases hStep : stepPool5Ix (full.map Pool5TxIx.kind) idx st ix with
    | none => rw [hStep] at hExec; cases hExec
    | some st1 =>
      rw [hStep] at hExec
      have hPend' := stepPool5Ix_preserves_pending_settle hDrop hPend hStep
      have hDropNext : full.drop (idx + 1) = rest := by
        have h1 : full.drop (idx + 1) = (full.drop idx).drop 1 := by
          rw [List.drop_drop, Nat.add_comm]
        rw [h1, hDrop]; rfl
      exact execPool5TxAux_closes_all_locks full (idx + 1) rest hDropNext hPend' hExec

private theorem execPool5TxAux_none_if_unmatched_begin (full : List Pool5TxIx) :
    ∀ (idx : Nat) (rem : List Pool5TxIx) (st : Pool5System) (lock : FlashLockEntry),
      full.drop idx = rem →
      (∃ k, rem[k]? = some (.flashBegin lock) ∧
        hasMatchingSettleAfter (full.map Pool5TxIx.kind) (idx + k) lock.lockId = false) →
      execPool5TxAux (full.map Pool5TxIx.kind) idx st rem = none
  | _, [], _, _, _, ⟨k, hk, _⟩ => by simp at hk
  | idx, ix :: rest, st, lock, hDrop, ⟨k, hk, hNoSettle⟩ => by
    unfold execPool5TxAux
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Nat.add_zero] at hk hNoSettle
      subst hk
      have hStepNone : stepPool5Ix (full.map Pool5TxIx.kind) idx st (.flashBegin lock) = none := by
        dsimp only [stepPool5Ix]
        split
        · next hOk => exact absurd hOk.2.2.2.2.2.1 (by rw [hNoSettle]; decide)
        · rfl
      rw [hStepNone]
    | succ k' =>
      simp only [List.getElem?_cons_succ] at hk
      cases hStep : stepPool5Ix (full.map Pool5TxIx.kind) idx st ix with
      | none => rfl
      | some st1 =>
        have hDropNext : full.drop (idx + 1) = rest := by
          have h1 : full.drop (idx + 1) = (full.drop idx).drop 1 := by
            rw [List.drop_drop, Nat.add_comm]
          rw [h1, hDrop]; rfl
        have hIdxEq : idx + 1 + k' = idx + (k' + 1) := by omega
        rw [← hIdxEq] at hNoSettle
        exact execPool5TxAux_none_if_unmatched_begin full (idx + 1) rest st1 lock
          hDropNext ⟨k', hk, hNoSettle⟩

/-- **`flash_lock_atomicity_no_unsettled_exit`:**
1. Any transaction containing `FLASH_BEGIN_CORECEIPT_FILL` for `lock` at index `k` without a
   matching later `FLASH_SETTLE_CORECEIPT_FILL` for `lock.lockId` in the same transaction
   deterministically traps (`execPool5Tx st tx = none`) and commits zero state transition
   (`applyPool5Tx st tx = st`).
2. Every committed transaction starting from `st.activeLocks = []` closes every ephemeral
   `FlashFillLock` (`st'.activeLocks = []`, zero leaked locks / zero unsettled flash loans!). -/
theorem flash_lock_atomicity_no_unsettled_exit (st : Pool5System) (tx : List Pool5TxIx) :
    (∀ (lock : FlashLockEntry) (k : Nat),
      tx[k]? = some (.flashBegin lock) →
      hasMatchingSettleAfter (tx.map Pool5TxIx.kind) k lock.lockId = false →
      execPool5Tx st tx = none ∧ applyPool5Tx st tx = st) ∧
    (st.activeLocks = [] → ∀ st', execPool5Tx st tx = some st' → st'.activeLocks = []) := by
  refine ⟨?_, ?_⟩
  · intro lock k hk hNoSettle
    have hNone : execPool5Tx st tx = none :=
      execPool5TxAux_none_if_unmatched_begin tx 0 tx st lock (by simp) ⟨k, hk, by simpa using hNoSettle⟩
    exact ⟨hNone, by unfold applyPool5Tx; rw [hNone]; rfl⟩
  · intro hEmpty st' hExec
    have hPend : LocksHavePendingSettle tx st.activeLocks := by
      intro l hl; rw [hEmpty] at hl; cases hl
    exact execPool5TxAux_closes_all_locks tx 0 tx (by simp) hPend hExec

/-! ### Rolling Partial-Fill Order Conservation & Ceiling Non-Leakage -/

/-- Exact integer ceiling `ceil(sold * fullFloor / totalSell)` matching
    `ShieldedCoReceiptTerms::min_buy_for_fill`. -/
def ceilMinBuy (sold fullFloor totalSell : Nat) : Nat :=
  (sold * fullFloor + (totalSell - 1)) / totalSell

/-- Ceiling division never rounds down against the maker on a single partial fill:
    `ceilMinBuy sold fullFloor totalSell * totalSell ≥ sold * fullFloor`. -/
theorem ceilMinBuy_mul_ge (sold fullFloor totalSell : Nat) (hTot : 0 < totalSell) :
    sold * fullFloor ≤ ceilMinBuy sold fullFloor totalSell * totalSell := by
  unfold ceilMinBuy
  have hdm := Nat.div_add_mod (sold * fullFloor + (totalSell - 1)) totalSell
  have hmod : (sold * fullFloor + (totalSell - 1)) % totalSell < totalSell :=
    Nat.mod_lt _ hTot
  rw [Nat.mul_comm] at hdm
  omega

/-- Valid rolling partial-fill sequence reducing remaining sell amount `remStart` to `remEnd`. -/
inductive RollingFillChain : Nat → Nat → List Nat → Prop where
  | nil (r : Nat) : RollingFillChain r r []
  | cons {remBefore sold remAfter remEnd : Nat} {rest : List Nat}
      (hPos : 0 < sold)
      (hConserve : sold + remAfter = remBefore)
      (hRest : RollingFillChain remAfter remEnd rest) :
      RollingFillChain remBefore remEnd (sold :: rest)

/-- **Rolling partial-fill conservation:** across any sequence of partial fills draining
    `remStart` to `remEnd`, `fills.sum + remEnd = remStart`. -/
theorem rolling_partial_fill_conserves_order {remStart remEnd : Nat} {fills : List Nat}
    (h : RollingFillChain remStart remEnd fills) :
    fills.sum + remEnd = remStart := by
  induction h with
  | nil r => simp
  | cons _ hConserve _ ih =>
    simp only [List.sum_cons]
    omega

/-- **Zero rounding leakage across arbitrary partial-fill splits:**
    When a full order of `totalSell` is filled across any number of partial fills `fills`
    (`fills.sum = totalSell`), the sum of per-fill ceiling minimum proceeds is at least
    `fullFloor` (splitting an order NEVER rounds down against the maker!). -/
theorem rolling_partial_fill_no_rounding_loss (fills : List Nat) (fullFloor totalSell : Nat)
    (hTot : 0 < totalSell) (hFull : fills.sum = totalSell) :
    fullFloor ≤ (fills.map (fun s => ceilMinBuy s fullFloor totalSell)).sum := by
  have hScaled : ∀ (xs : List Nat),
      xs.sum * fullFloor ≤ (xs.map (fun s => ceilMinBuy s fullFloor totalSell)).sum * totalSell := by
    intro xs
    induction xs with
    | nil => simp
    | cons s rest ih =>
      simp only [List.sum_cons, List.map_cons, Nat.add_mul]
      have h1 := ceilMinBuy_mul_ge s fullFloor totalSell hTot
      omega
  have hAll := hScaled fills
  rw [hFull, Nat.mul_comm totalSell fullFloor] at hAll
  exact Nat.le_of_mul_le_mul_right hAll hTot

/-! ### Negative Falsifiability Teeth (Over-Withdrawal, Underpayment, Overfill, Unpaired Flash) -/

/-- **Negative Tooth (`tooth_pool5_over_withdrawal_rejected`):**
Attempting to withdraw `pubOut` exceeding either `vault.liability` or `vault.actualBalance`
traps (`= none`) and commits zero state change. -/
theorem tooth_pool5_over_withdrawal_rejected (st : Pool5System) (txAsset : Digest32)
    (eff0 eff1 o0 o1 o2 pubOut : Nat)
    (hOver : (st.vault txAsset).liability < pubOut ∨ (st.vault txAsset).actualBalance < pubOut) :
    execPool5Tx st [.spend txAsset eff0 eff1 o0 o1 o2 pubOut] = none ∧
    applyPool5Tx st [.spend txAsset eff0 eff1 o0 o1 o2 pubOut] = st := by
  have hStepNone :
      stepPool5Ix ([Pool5TxIx.spend txAsset eff0 eff1 o0 o1 o2 pubOut].map Pool5TxIx.kind)
        0 st (.spend txAsset eff0 eff1 o0 o1 o2 pubOut) = none := by
    dsimp only [stepPool5Ix]
    split
    · next hOk => rcases hOver with h1 | h2 <;> omega
    · rfl
  have hNone : execPool5Tx st [.spend txAsset eff0 eff1 o0 o1 o2 pubOut] = none := by
    unfold execPool5Tx execPool5TxAux
    rw [hStepNone]
  exact ⟨hNone, by unfold applyPool5Tx; rw [hNone]; rfl⟩

/-- A `FLASH_SETTLE_CORECEIPT_FILL` that delivers less than `lock.minBuyRequired` aborts the whole
transaction: no debit, no nullifier, no change of state. -/
theorem tooth_partial_fill_underpayment_aborts_tx (st : Pool5System) (lock : FlashLockEntry)
    (buyDelivered actualBuyIn : Nat)
    (hShortfall : buyDelivered < lock.minBuyRequired) :
    let tx := [Pool5TxIx.flashBegin lock, Pool5TxIx.externalSwap,
               Pool5TxIx.flashSettle lock.lockId buyDelivered actualBuyIn]
    execPool5Tx st tx = none ∧ applyPool5Tx st tx = st := by
  intro tx
  have hNone : execPool5Tx st tx = none := by
    unfold execPool5Tx execPool5TxAux
    cases hBegin : stepPool5Ix (tx.map Pool5TxIx.kind) 0 st (.flashBegin lock) with
    | none => rfl
    | some st1 =>
      have hLocks : st1.activeLocks = lock :: st.activeLocks := by
        dsimp only [stepPool5Ix] at hBegin
        split at hBegin
        · injection hBegin with hEq; subst hEq; rfl
        · cases hBegin
      have hFind : st1.activeLocks.find? (fun l => decide (l.lockId = lock.lockId)) = some lock := by
        rw [hLocks]
        simp
      have hSettleNone :
          stepPool5Ix (tx.map Pool5TxIx.kind) 2 st1
            (.flashSettle lock.lockId buyDelivered actualBuyIn) = none := by
        dsimp only [stepPool5Ix]
        rw [hFind]
        dsimp only
        split
        · next hOk => omega
        · rfl
      dsimp only [execPool5TxAux]
      have hSwap : stepPool5Ix (tx.map Pool5TxIx.kind) 1 st1 .externalSwap = some st1 := rfl
      rw [hSwap]
      dsimp only [execPool5TxAux]
      rw [hSettleNone]
  exact ⟨hNone, by unfold applyPool5Tx; rw [hNone]; rfl⟩

/-- **Negative Tooth (`tooth_partial_fill_overfill_rejected`):**
Attempting a flash-fill with `lock.soldAmount > lock.remBefore` traps and commits zero state change. -/
theorem tooth_partial_fill_overfill_rejected (st : Pool5System) (lock : FlashLockEntry)
    (buyDelivered actualBuyIn : Nat) (hOver : lock.remBefore < lock.soldAmount) :
    let tx := [Pool5TxIx.flashBegin lock, Pool5TxIx.flashSettle lock.lockId buyDelivered actualBuyIn]
    execPool5Tx st tx = none ∧ applyPool5Tx st tx = st := by
  intro tx
  have hStepNone : stepPool5Ix (tx.map Pool5TxIx.kind) 0 st (.flashBegin lock) = none := by
    dsimp only [stepPool5Ix]
    split
    · next hOk => omega
    · rfl
  have hNone : execPool5Tx st tx = none := by
    unfold execPool5Tx execPool5TxAux
    rw [hStepNone]
  exact ⟨hNone, by unfold applyPool5Tx; rw [hNone]; rfl⟩

/-- **Negative Tooth (`tooth_unpaired_flash_begin_aborts_tx`):**
A standalone `[FLASH_BEGIN_CORECEIPT_FILL]` with no matching same-tx `FLASH_SETTLE_CORECEIPT_FILL`
traps immediately at the Instructions-sysvar check and commits zero state change. -/
theorem tooth_unpaired_flash_begin_aborts_tx (st : Pool5System) (lock : FlashLockEntry) :
    execPool5Tx st [.flashBegin lock] = none ∧ applyPool5Tx st [.flashBegin lock] = st :=
  (flash_lock_atomicity_no_unsettled_exit st [.flashBegin lock]).1 lock 0 rfl (by
    simp [hasMatchingSettleAfter])

/-! ## 8. Merkle-Leaf + Spent-Nullifier `Pool5ModelState` & 1-Note-1-Nullifier Law (`opcodes 97..=102`)

Models leaf membership and circuit-keyed nullifier uniqueness across `SPEND_POOL5_PRIVATE` (98),
`FLASH_BEGIN/SETTLE_CORECEIPT_FILL` (99/100), `CANCEL_OR_RECLAIM_CORECEIPT` (101), and
`SETTLE_POOL5_PAYWORD` (102). Nullifiers are keyed by spending circuit (`KeyKind`: `skSpend`,
`coreceiptFillKey`, `paywordKey`), each `NoteKind` (`standard`, `coreceipt`, `payword`) is accepted
exclusively by its matching circuit family, and exact `unspentNoteSum` reduction holds up to an
explicit finite-tree `TraceCollision` witness (zero uninhabited global injectivity assumptions). -/

/-- Typed `DRGPOOL5` note domain (`app_tag` dispatch across opcodes `98..=102`). -/
inductive NoteKind where
  | standard
  | coreceipt
  | payword
  deriving DecidableEq

/-- Spending-circuit key family deriving `pool5_nullifier(key, cm, leaf_idx, scope)`. -/
inductive KeyKind where
  | skSpend
  | coreceiptFillKey
  | paywordKey
  deriving DecidableEq

/-- Each note kind admits exactly one spending-key family under strict `app_tag` type isolation. -/
def NoteKind.keyKind : NoteKind → KeyKind
  | .standard => .skSpend
  | .coreceipt => .coreceiptFillKey
  | .payword => .paywordKey

/-- Shielded `DRGPOOL5` note entry stored at a leaf slot of `Pool5ModelState.tree`. -/
structure Note5 where
  asset : Digest32
  amount : Nat
  kind : NoteKind
  saltTag : Digest32
  deriving DecidableEq

/-- Full Merkle-leaf + spent-nullifier model state of `DRGPOOL5` (`opcodes 97..=102`). -/
structure Pool5ModelState where
  tree : List Note5
  spent : List Digest32
  liability : Digest32 → Nat

def Pool5ModelState.empty : Pool5ModelState where
  tree := []
  spent := []
  liability := fun _ => 0

/-- Circuit-keyed nullifier function `pool5_nullifier(keyKind, leafIdx, note)`. -/
abbrev Note5NullifierFn := KeyKind → Nat → Note5 → Digest32

/-- Canonical nullifier of leaf `(idx, note)` under its unique admissible spending circuit. -/
def canonicalNf (nfOf : Note5NullifierFn) (idx : Nat) (n : Note5) : Digest32 :=
  nfOf n.kind.keyKind idx n

/-- Two leaves of `tree`, at different positions, with one canonical nullifier: a collision of
    `canonicalNf` among the tree's own leaves `(note, index)`, the inputs the pool hashed. -/
def TraceCollision (nfOf : Note5NullifierFn) (tree : List Note5) : Prop :=
  Dsig.CollisionIn (fun p : Note5 × Nat => canonicalNf nfOf p.2 p.1) tree.zipIdx

theorem TraceCollision.intro {nfOf : Note5NullifierFn} {tree : List Note5} {i j : Nat} {n1 n2 : Note5}
    (ne : i ≠ j) (h1 : tree[i]? = some n1) (h2 : tree[j]? = some n2)
    (eq : canonicalNf nfOf i n1 = canonicalNf nfOf j n2) : TraceCollision nfOf tree :=
  ⟨(n1, i), List.mem_zipIdx_iff_getElem?.2 h1, (n2, j), List.mem_zipIdx_iff_getElem?.2 h2,
    fun h => ne (congrArg Prod.snd h), eq⟩

/-- Sum of `amount` over all unspent leaves of `asset` in `tree` (`canonicalNf nfOf idx note ∉ spent`). -/
def unspentSumFrom (nfOf : Note5NullifierFn) (spent : List Digest32) (asset : Digest32) :
    Nat → List Note5 → Nat
  | _, [] => 0
  | idx, n :: rest =>
      (if n.asset = asset ∧ canonicalNf nfOf idx n ∉ spent then n.amount else 0) +
        unspentSumFrom nfOf spent asset (idx + 1) rest

/-- Total unspent shielded value of `asset` across every inserted leaf of `st.tree`. -/
def unspentNoteSum (nfOf : Note5NullifierFn) (st : Pool5ModelState) (asset : Digest32) : Nat :=
  unspentSumFrom nfOf st.spent asset 0 st.tree

/-- All `DRGPOOL5` leaf-consuming and leaf-inserting actions (`opcodes 97..=102`). -/
inductive Pool5ModelAction where
  /-- Opcode `97` (`DEPOSIT_POOL5_NOTE`): credit `note.amount` and append `note`. -/
  | deposit (note : Note5)
  /-- Opcode `98` (`SPEND_POOL5_PRIVATE`): consume one `.standard` note under `.skSpend`,
      emit shielded outputs (all same asset) + `pubOut`. -/
  | spendStandard (leafIdx : Nat) (outs : List Note5) (pubOut : Nat)
  /-- Opcodes `99 + 100` (`FLASH_BEGIN` + `FLASH_SETTLE`): consume one `.coreceipt` note under
      `.coreceiptFillKey`, emit `BuyProceedsNote` and optional `RemainderCoReceiptNote`. -/
  | coreceiptFlashFill (leafIdx : Nat) (sold : Nat) (buyNote : Note5) (remNote : Option Note5)
  /-- Opcode `101` (`CANCEL_OR_RECLAIM_CORECEIPT`): consume one `.coreceipt` note under the
      **same** `.coreceiptFillKey`, emitting optional `.standard` `RefundNote` + `publicOut`. -/
  | coreceiptCancelOrReclaim (leafIdx : Nat) (publicOut : Nat) (refundNote : Option Note5)
  /-- Opcode `102` (`SETTLE_POOL5_PAYWORD`): consume one `.payword` channel note under
      `.paywordKey`, emitting optional `.standard` payee proceeds & payer refund notes. -/
  | paywordSettle (leafIdx : Nat) (payeeNote : Option Note5) (payerRefundNote : Option Note5)

def Pool5ModelState.setLiability (st : Pool5ModelState) (m : Digest32) (v : Nat) : Pool5ModelState :=
  { st with liability := fun k => if k = m then v else st.liability k }

/-- Total amount of a list of output notes of asset `m`. -/
def notesSumOf (m : Digest32) : List Note5 → Nat
  | [] => 0
  | n :: rest => (if n.asset = m then n.amount else 0) + notesSumOf m rest

def optNoteAmt : Option Note5 → Nat
  | none => 0
  | some r => r.amount

def optRemOk (sellAsset : Digest32) : Option Note5 → Bool
  | none => true
  | some r => decide (r.asset = sellAsset) && decide (r.kind = .coreceipt) && decide (0 < r.amount)

def optRefOk (sellAsset : Digest32) : Option Note5 → Bool
  | none => true
  | some r => decide (r.asset = sellAsset) && decide (r.kind = .standard) && decide (0 < r.amount)

def optNoteList : Option Note5 → List Note5
  | none => []
  | some r => [r]

/-- Step `Pool5ModelState` by one opcode in `97..=102` (`none` = rejected / aborted on-chain). -/
def stepPool5Model (nfOf : Note5NullifierFn) (st : Pool5ModelState) :
    Pool5ModelAction → Option Pool5ModelState
  | .deposit note =>
      if 0 < note.amount then
        some {
          tree := st.tree ++ [note]
          spent := st.spent
          liability := fun m => if m = note.asset then st.liability m + note.amount else st.liability m
        }
      else none
  | .spendStandard leafIdx outs pubOut =>
      match st.tree[leafIdx]? with
      | none => none
      | some inp =>
          let nf := nfOf .skSpend leafIdx inp
          if inp.kind = .standard ∧
             nf ∉ st.spent ∧
             (∀ o ∈ outs, o.asset = inp.asset) ∧
             notesSumOf inp.asset outs + pubOut = inp.amount ∧
             pubOut ≤ st.liability inp.asset then
            some {
              tree := st.tree ++ outs
              spent := nf :: st.spent
              liability := fun m =>
                if m = inp.asset then st.liability m - pubOut else st.liability m
            }
          else none
  | .coreceiptFlashFill leafIdx sold buyNote remNote =>
      match st.tree[leafIdx]? with
      | none => none
      | some inp =>
          let nf := nfOf .coreceiptFillKey leafIdx inp
          if inp.kind = .coreceipt ∧
             nf ∉ st.spent ∧
             0 < sold ∧
             sold + optNoteAmt remNote = inp.amount ∧
             optRemOk inp.asset remNote = true ∧
             buyNote.asset ≠ inp.asset ∧
             buyNote.kind = .standard ∧
             0 < buyNote.amount ∧
             sold ≤ st.liability inp.asset then
            some {
              tree := st.tree ++ (buyNote :: optNoteList remNote)
              spent := nf :: st.spent
              liability := fun m =>
                if m = inp.asset then st.liability m - sold
                else if m = buyNote.asset then st.liability m + buyNote.amount
                else st.liability m
            }
          else none
  | .coreceiptCancelOrReclaim leafIdx publicOut refundNote =>
      match st.tree[leafIdx]? with
      | none => none
      | some inp =>
          let nf := nfOf .coreceiptFillKey leafIdx inp
          if inp.kind = .coreceipt ∧
             nf ∉ st.spent ∧
             publicOut + optNoteAmt refundNote = inp.amount ∧
             optRefOk inp.asset refundNote = true ∧
             publicOut ≤ st.liability inp.asset then
            some {
              tree := st.tree ++ optNoteList refundNote
              spent := nf :: st.spent
              liability := fun m =>
                if m = inp.asset then st.liability m - publicOut else st.liability m
            }
          else none
  | .paywordSettle leafIdx payeeNote payerRefundNote =>
      match st.tree[leafIdx]? with
      | none => none
      | some inp =>
          let nf := nfOf .paywordKey leafIdx inp
          if inp.kind = .payword ∧
             nf ∉ st.spent ∧
             optNoteAmt payeeNote + optNoteAmt payerRefundNote = inp.amount ∧
             optRefOk inp.asset payeeNote = true ∧
             optRefOk inp.asset payerRefundNote = true then
            some {
              tree := st.tree ++ optNoteList payeeNote ++ optNoteList payerRefundNote
              spent := nf :: st.spent
              liability := st.liability
            }
          else none

/-- The leaf index targeted by a leaf-consuming action (`opcodes 98..=102`). -/
def Pool5ModelAction.consumedLeaf? : Pool5ModelAction → Option Nat
  | .deposit _ => none
  | .spendStandard idx _ _ => some idx
  | .coreceiptFlashFill idx _ _ _ => some idx
  | .coreceiptCancelOrReclaim idx _ _ => some idx
  | .paywordSettle idx _ _ => some idx

/-- Multi-step execution trace over `Pool5ModelState` (skipping rejected actions as atomic reverts). -/
def runPool5Model (nfOf : Note5NullifierFn) : Pool5ModelState → List Pool5ModelAction → Pool5ModelState
  | st, [] => st
  | st, a :: rest => runPool5Model nfOf ((stepPool5Model nfOf st a).getD st) rest

private theorem unspentSumFrom_append (nfOf : Note5NullifierFn) (spent : List Digest32)
    (asset : Digest32) :
    ∀ (base : Nat) (xs ys : List Note5),
      unspentSumFrom nfOf spent asset base (xs ++ ys) =
        unspentSumFrom nfOf spent asset base xs +
        unspentSumFrom nfOf spent asset (base + xs.length) ys
  | base, [], ys => by simp [unspentSumFrom]
  | base, x :: xs, ys => by
      simp only [List.cons_append, unspentSumFrom, List.length_cons]
      have ih := unspentSumFrom_append nfOf spent asset (base + 1) xs ys
      have hidx : base + 1 + xs.length = base + (xs.length + 1) := by omega
      rw [hidx] at ih
      omega

private theorem unspentSumFrom_cons_spent (nfOf : Note5NullifierFn)
    (spent : List Digest32) (asset : Digest32) (targetIdx : Nat) (targetNote : Note5)
    (hFresh : canonicalNf nfOf targetIdx targetNote ∉ spent) :
    ∀ (base : Nat) (xs : List Note5),
      (∀ k n, base + k ≠ targetIdx → xs[k]? = some n →
        canonicalNf nfOf (base + k) n ≠ canonicalNf nfOf targetIdx targetNote) →
      (base ≤ targetIdx → targetIdx - base < xs.length → xs[targetIdx - base]? = some targetNote) →
      unspentSumFrom nfOf (canonicalNf nfOf targetIdx targetNote :: spent) asset base xs +
        (if base ≤ targetIdx ∧ xs[targetIdx - base]? = some targetNote ∧ targetNote.asset = asset
         then targetNote.amount else 0) =
      unspentSumFrom nfOf spent asset base xs
  | _, [], _, _ => by simp [unspentSumFrom]
  | base, x :: xs, hNoCol, hAt => by
      have hNoColTail : ∀ k n, base + 1 + k ≠ targetIdx → xs[k]? = some n →
          canonicalNf nfOf (base + 1 + k) n ≠ canonicalNf nfOf targetIdx targetNote := by
        intro k n hne hget
        have hstep := hNoCol (k + 1) n (by omega) (by simpa using hget)
        have hidx : base + (k + 1) = base + 1 + k := by omega
        rwa [hidx] at hstep
      have hAtTail : base + 1 ≤ targetIdx → targetIdx - (base + 1) < xs.length →
          xs[targetIdx - (base + 1)]? = some targetNote := by
        intro hle hlt
        have h1 := hAt (by omega) (by simp; omega)
        have hsub : targetIdx - base = (targetIdx - (base + 1)) + 1 := by omega
        rw [hsub] at h1
        simpa using h1
      have ih := unspentSumFrom_cons_spent nfOf spent asset targetIdx targetNote hFresh
        (base + 1) xs hNoColTail hAtTail
      simp only [unspentSumFrom]
      by_cases heq : base = targetIdx
      · subst heq
        have hx : x = targetNote := by
          have h1 := hAt (Nat.le_refl base) (by simp)
          simpa using h1
        subst hx
        have hgt : ¬ (base + 1 ≤ base) := by omega
        simp only [Nat.le_refl, Nat.sub_self, List.getElem?_cons_zero, true_and,
          hgt, false_and, ↓reduceIte, Nat.add_zero, List.mem_cons, not_or, not_true_eq_false,
          hFresh, not_false_eq_true, and_true] at ih ⊢
        by_cases ha : x.asset = asset <;> simp [ha] <;> omega
      · have hne : canonicalNf nfOf base x ≠ canonicalNf nfOf targetIdx targetNote :=
          hNoCol 0 x (by omega) (by simp)
        simp only [List.mem_cons, hne, false_or]
        by_cases hlt : base < targetIdx
        · have hle : base ≤ targetIdx := by omega
          have hle1 : base + 1 ≤ targetIdx := by omega
          have hsub : targetIdx - base = (targetIdx - (base + 1)) + 1 := by omega
          simp only [hle, hle1, true_and, hsub, List.getElem?_cons_succ] at ih ⊢
          omega
        · have hnle : ¬ (base ≤ targetIdx) := by omega
          have hnle1 : ¬ (base + 1 ≤ targetIdx) := by omega
          simp only [hnle, hnle1, false_and, ↓reduceIte, Nat.add_zero] at ih ⊢
          omega

private theorem stepPool5Model_preserves_tree_prefix {nfOf : Note5NullifierFn}
    {st st' : Pool5ModelState} {a : Pool5ModelAction}
    (hStep : stepPool5Model nfOf st a = some st') :
    (∀ idx, idx < st.tree.length → st'.tree[idx]? = st.tree[idx]?) ∧
    (∀ nf, nf ∈ st.spent → nf ∈ st'.spent) ∧
    st.tree.length ≤ st'.tree.length := by
  cases a with
  | deposit note =>
    dsimp only [stepPool5Model] at hStep
    split at hStep
    · injection hStep with hEq; subst hEq
      refine ⟨fun idx hlt => List.getElem?_append_left hlt, fun _ h => h, by simp⟩
    · cases hStep
  | spendStandard leafIdx outs pubOut =>
    dsimp only [stepPool5Model] at hStep
    cases hget : st.tree[leafIdx]? with
    | none => rw [hget] at hStep; cases hStep
    | some inp =>
      rw [hget] at hStep; dsimp only at hStep
      split at hStep
      · injection hStep with hEq; subst hEq
        refine ⟨fun idx hlt => List.getElem?_append_left hlt,
          fun _ h => List.mem_cons_of_mem _ h, by simp⟩
      · cases hStep
  | coreceiptFlashFill leafIdx sold buyNote remNote =>
    dsimp only [stepPool5Model] at hStep
    cases hget : st.tree[leafIdx]? with
    | none => rw [hget] at hStep; cases hStep
    | some inp =>
      rw [hget] at hStep; dsimp only at hStep
      split at hStep
      · injection hStep with hEq; subst hEq
        refine ⟨fun idx hlt => List.getElem?_append_left hlt,
          fun _ h => List.mem_cons_of_mem _ h, by simp⟩
      · cases hStep
  | coreceiptCancelOrReclaim leafIdx publicOut refundNote =>
    dsimp only [stepPool5Model] at hStep
    cases hget : st.tree[leafIdx]? with
    | none => rw [hget] at hStep; cases hStep
    | some inp =>
      rw [hget] at hStep; dsimp only at hStep
      split at hStep
      · injection hStep with hEq; subst hEq
        refine ⟨fun idx hlt => List.getElem?_append_left hlt,
          fun _ h => List.mem_cons_of_mem _ h, by simp⟩
      · cases hStep
  | paywordSettle leafIdx payeeNote payerRefundNote =>
    dsimp only [stepPool5Model] at hStep
    cases hget : st.tree[leafIdx]? with
    | none => rw [hget] at hStep; cases hStep
    | some inp =>
      rw [hget] at hStep; dsimp only at hStep
      split at hStep
      · injection hStep with hEq; subst hEq
        refine ⟨fun idx hlt => ?_, fun _ h => List.mem_cons_of_mem _ h, by simp⟩
        rw [List.append_assoc]
        exact List.getElem?_append_left hlt
      · cases hStep

private theorem runPool5Model_preserves_tree_and_spent (nfOf : Note5NullifierFn)
    (trace : List Pool5ModelAction) :
    ∀ (st : Pool5ModelState),
      (∀ idx, idx < st.tree.length → (runPool5Model nfOf st trace).tree[idx]? = st.tree[idx]?) ∧
      (∀ nf, nf ∈ st.spent → nf ∈ (runPool5Model nfOf st trace).spent) := by
  induction trace with
  | nil => intro st; exact ⟨fun _ _ => rfl, fun _ h => h⟩
  | cons a rest ih =>
    intro st
    unfold runPool5Model
    cases hStep : stepPool5Model nfOf st a with
    | none =>
      dsimp only [Option.getD]
      exact ih st
    | some st1 =>
      dsimp only [Option.getD]
      have h1 := stepPool5Model_preserves_tree_prefix hStep
      have h2 := ih st1
      exact ⟨fun idx hlt => (h2.1 idx (Nat.lt_of_lt_of_le hlt h1.2.2)).trans (h1.1 idx hlt),
        fun nf h => h2.2 nf (h1.2.1 nf h)⟩

/-- **1-Note-1-Nullifier Law (`note5_unique_nullifier_per_leaf`, `opcodes 98..=102`):**
1. **Strict Type Isolation Across All Typed Circuits:** Standard spend (`opcode 98`) accepts only
   `.standard`, `CoReceipt` fill/cancel (`opcodes 99..=101`) accept only `.coreceipt`, and
   `PayWord` settle (`opcode 102`) accepts only `.payword`.
2. **At-Most-Once Consumption & Finite-Tree `TraceCollision` Dichotomy (zero global injectivity):**
   Once any action `a1` consumes `(idx, note)`, `canonicalNf nfOf idx note` is permanently recorded
   in `spent`, either reducing the pre-existing prefix's `unspentNoteSum` by `note.amount` exactly
   once OR exhibiting an explicit finite-tree `TraceCollision nfOf st.tree`; and after ANY trace
   `mid`, ANY second action `a2` targeting `idx` across opcodes `98..=102` traps. -/
theorem note5_unique_nullifier_per_leaf (nfOf : Note5NullifierFn) :
    -- (1) Strict 3-way note kind isolation across opcodes 98..=102:
    (∀ (st : Pool5ModelState) (idx : Nat) (n : Note5) (outs : List Note5) (pubOut : Nat),
      st.tree[idx]? = some n → n.kind ≠ .standard →
      stepPool5Model nfOf st (.spendStandard idx outs pubOut) = none) ∧
    (∀ (st : Pool5ModelState) (idx : Nat) (n : Note5) (sold : Nat) (b : Note5) (r : Option Note5),
      st.tree[idx]? = some n → n.kind ≠ .coreceipt →
      stepPool5Model nfOf st (.coreceiptFlashFill idx sold b r) = none) ∧
    (∀ (st : Pool5ModelState) (idx : Nat) (n : Note5) (pubOut : Nat) (r : Option Note5),
      st.tree[idx]? = some n → n.kind ≠ .coreceipt →
      stepPool5Model nfOf st (.coreceiptCancelOrReclaim idx pubOut r) = none) ∧
    (∀ (st : Pool5ModelState) (idx : Nat) (n : Note5) (p r : Option Note5),
      st.tree[idx]? = some n → n.kind ≠ .payword →
      stepPool5Model nfOf st (.paywordSettle idx p r) = none) ∧
    -- (2) Unique circuit-keyed nullifier, finite-tree TraceCollision dichotomy, & at-most-once spend:
    (∀ (st st1 : Pool5ModelState) (a1 a2 : Pool5ModelAction) (mid : List Pool5ModelAction)
       (idx : Nat) (note : Note5),
      st.tree[idx]? = some note →
      a1.consumedLeaf? = some idx →
      stepPool5Model nfOf st a1 = some st1 →
      canonicalNf nfOf idx note ∈ st1.spent ∧
      (unspentSumFrom nfOf st1.spent note.asset 0 st.tree + note.amount =
          unspentNoteSum nfOf st note.asset ∨
        TraceCollision nfOf st.tree) ∧
      (a2.consumedLeaf? = some idx →
        stepPool5Model nfOf (runPool5Model nfOf st1 mid) a2 = none)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro st idx n outs pubOut hget hne
    dsimp only [stepPool5Model]; rw [hget]; dsimp only
    split
    · next hOk => exact absurd hOk.1 hne
    · rfl
  · intro st idx n sold b r hget hne
    dsimp only [stepPool5Model]; rw [hget]; dsimp only
    split
    · next hOk => exact absurd hOk.1 hne
    · rfl
  · intro st idx n pubOut r hget hne
    dsimp only [stepPool5Model]; rw [hget]; dsimp only
    split
    · next hOk => exact absurd hOk.1 hne
    · rfl
  · intro st idx n p r hget hne
    dsimp only [stepPool5Model]; rw [hget]; dsimp only
    split
    · next hOk => exact absurd hOk.1 hne
    · rfl
  · intro st st1 a1 a2 mid idx note hget ha1 hStep1
    have hlt : idx < st.tree.length := by
      cases h : st.tree[idx]? with
      | none => rw [h] at hget; cases hget
      | some _ => exact (List.getElem?_eq_some_iff.1 h).1
    have hSpent1 : st1.spent = canonicalNf nfOf idx note :: st.spent ∧
        canonicalNf nfOf idx note ∉ st.spent := by
      cases a1 with
      | deposit _ => simp [Pool5ModelAction.consumedLeaf?] at ha1
      | spendStandard i outs pubOut =>
        simp [Pool5ModelAction.consumedLeaf?] at ha1; subst ha1
        dsimp only [stepPool5Model] at hStep1; rw [hget] at hStep1; dsimp only at hStep1
        split at hStep1
        · next hOk =>
          injection hStep1 with hEq; subst hEq
          have hnf : canonicalNf nfOf i note = nfOf .skSpend i note := by
            simp [canonicalNf, hOk.1, NoteKind.keyKind]
          rw [hnf]; exact ⟨rfl, hOk.2.1⟩
        · cases hStep1
      | coreceiptFlashFill i sold b r =>
        simp [Pool5ModelAction.consumedLeaf?] at ha1; subst ha1
        dsimp only [stepPool5Model] at hStep1; rw [hget] at hStep1; dsimp only at hStep1
        split at hStep1
        · next hOk =>
          injection hStep1 with hEq; subst hEq
          have hnf : canonicalNf nfOf i note = nfOf .coreceiptFillKey i note := by
            simp [canonicalNf, hOk.1, NoteKind.keyKind]
          rw [hnf]; exact ⟨rfl, hOk.2.1⟩
        · cases hStep1
      | coreceiptCancelOrReclaim i pubOut r =>
        simp [Pool5ModelAction.consumedLeaf?] at ha1; subst ha1
        dsimp only [stepPool5Model] at hStep1; rw [hget] at hStep1; dsimp only at hStep1
        split at hStep1
        · next hOk =>
          injection hStep1 with hEq; subst hEq
          have hnf : canonicalNf nfOf i note = nfOf .coreceiptFillKey i note := by
            simp [canonicalNf, hOk.1, NoteKind.keyKind]
          rw [hnf]; exact ⟨rfl, hOk.2.1⟩
        · cases hStep1
      | paywordSettle i p r =>
        simp [Pool5ModelAction.consumedLeaf?] at ha1; subst ha1
        dsimp only [stepPool5Model] at hStep1; rw [hget] at hStep1; dsimp only at hStep1
        split at hStep1
        · next hOk =>
          injection hStep1 with hEq; subst hEq
          have hnf : canonicalNf nfOf i note = nfOf .paywordKey i note := by
            simp [canonicalNf, hOk.1, NoteKind.keyKind]
          rw [hnf]; exact ⟨rfl, hOk.2.1⟩
        · cases hStep1
    have hIn1 : canonicalNf nfOf idx note ∈ st1.spent := by rw [hSpent1.1]; exact List.mem_cons_self
    have hSumOrCol : unspentSumFrom nfOf st1.spent note.asset 0 st.tree + note.amount =
        unspentNoteSum nfOf st note.asset ∨ TraceCollision nfOf st.tree := by
      by_cases hCol : TraceCollision nfOf st.tree
      · exact Or.inr hCol
      · left
        rw [hSpent1.1]
        have hNoCol : ∀ k n, 0 + k ≠ idx → st.tree[k]? = some n →
            canonicalNf nfOf (0 + k) n ≠ canonicalNf nfOf idx note := by
          intro k n hne hk hEq
          exact hCol (TraceCollision.intro (by omega) hk hget (by simpa using hEq))
        have h := unspentSumFrom_cons_spent nfOf st.spent note.asset idx note hSpent1.2 0 st.tree
          hNoCol (fun _ _ => by simpa using hget)
        simpa [unspentNoteSum, hget] using h
    refine ⟨hIn1, hSumOrCol, ?_⟩
    intro ha2
    have hPre1 := stepPool5Model_preserves_tree_prefix hStep1
    have hMid := runPool5Model_preserves_tree_and_spent nfOf mid st1
    let st2 := runPool5Model nfOf st1 mid
    have hLeaf2 : st2.tree[idx]? = some note :=
      (hMid.1 idx (Nat.lt_of_lt_of_le hlt hPre1.2.2)).trans ((hPre1.1 idx hlt).trans hget)
    have hSpent2 : canonicalNf nfOf idx note ∈ st2.spent := hMid.2 _ hIn1
    cases a2 with
    | deposit _ => simp [Pool5ModelAction.consumedLeaf?] at ha2
    | spendStandard i outs pubOut =>
      simp [Pool5ModelAction.consumedLeaf?] at ha2; subst ha2
      dsimp only [stepPool5Model]; rw [hLeaf2]; dsimp only
      split
      · next hOk =>
        have hnf : canonicalNf nfOf i note = nfOf .skSpend i note := by
          simp [canonicalNf, hOk.1, NoteKind.keyKind]
        rw [hnf] at hSpent2; exact absurd hSpent2 hOk.2.1
      · rfl
    | coreceiptFlashFill i sold b r =>
      simp [Pool5ModelAction.consumedLeaf?] at ha2; subst ha2
      dsimp only [stepPool5Model]; rw [hLeaf2]; dsimp only
      split
      · next hOk =>
        have hnf : canonicalNf nfOf i note = nfOf .coreceiptFillKey i note := by
          simp [canonicalNf, hOk.1, NoteKind.keyKind]
        rw [hnf] at hSpent2; exact absurd hSpent2 hOk.2.1
      · rfl
    | coreceiptCancelOrReclaim i pubOut r =>
      simp [Pool5ModelAction.consumedLeaf?] at ha2; subst ha2
      dsimp only [stepPool5Model]; rw [hLeaf2]; dsimp only
      split
      · next hOk =>
        have hnf : canonicalNf nfOf i note = nfOf .coreceiptFillKey i note := by
          simp [canonicalNf, hOk.1, NoteKind.keyKind]
        rw [hnf] at hSpent2; exact absurd hSpent2 hOk.2.1
      · rfl
    | paywordSettle i p r =>
      simp [Pool5ModelAction.consumedLeaf?] at ha2; subst ha2
      dsimp only [stepPool5Model]; rw [hLeaf2]; dsimp only
      split
      · next hOk =>
        have hnf : canonicalNf nfOf i note = nfOf .paywordKey i note := by
          simp [canonicalNf, hOk.1, NoteKind.keyKind]
        rw [hnf] at hSpent2; exact absurd hSpent2 hOk.2.1
      · rfl

end Dreggference.VaultInvariants

#assert_std_axioms
  Dreggference.VaultInvariants.protocolConfig_encoded_length
  Dreggference.VaultInvariants.operatorBond_encoded_length
  Dreggference.VaultInvariants.modelRecord_encoded_length
  Dreggference.VaultInvariants.payment_split_conserves_total
  Dreggference.VaultInvariants.dregg_payment_zero_treasury_and_full_worker
  Dreggference.VaultInvariants.slash_split_rejects_zero_bps
  Dreggference.VaultInvariants.slash_split_conserves_bond
  Dreggference.VaultInvariants.dispute_lock_blocks_withdrawal
  Dreggference.VaultInvariants.le_unbondDelay
  Dreggference.VaultInvariants.no_withdrawal_while_disputed
  Dreggference.VaultInvariants.withdrawal_after_every_verdict
  Dreggference.VaultInvariants.withdrawal_after_court_window
  Dreggference.VaultInvariants.short_delay_empties_bond
  Dreggference.VaultInvariants.deployed_delay_covers_court
  Dreggference.VaultInvariants.isqrtAux_le_mono
  Dreggference.VaultInvariants.isqrtAux_eq_of_gt
  Dreggference.VaultInvariants.isqrt_mono
  Dreggference.VaultInvariants.reputation_weight_monotone_in_bond
  Dreggference.VaultInvariants.reputation_weight_monotone_in_epochs
  Dreggference.VaultInvariants.reputation_weight_capped_by_sqrt
  Dreggference.VaultInvariants.deployed_payment_split_conserves
  Dreggference.VaultInvariants.deployed_slash_conserves
  Dreggference.VaultInvariants.deployed_reputation_capped_4x
  Dreggference.VaultInvariants.zero_fee_tab_self_deal_nonpositive_roi
  Dreggference.VaultInvariants.zero_fee_tab_self_deal_strictly_negative
  Dreggference.VaultInvariants.dregg_tab_capped_reward_zero
  Dreggference.VaultInvariants.uncapped_zero_fee_reward_admits_wash_trade
  Dreggference.VaultInvariants.deployed_self_deal_nonpositive_roi
  Dreggference.VaultInvariants.pool5_wire_lengths_exact
  Dreggference.VaultInvariants.pool5System_init_solvent
  Dreggference.VaultInvariants.stepPool5Ix_preserves_solvency
  Dreggference.VaultInvariants.execPool5TxAux_preserves_solvency
  Dreggference.VaultInvariants.pool5_vault_solvency_preserved
  Dreggference.VaultInvariants.flash_lock_atomicity_no_unsettled_exit
  Dreggference.VaultInvariants.ceilMinBuy_mul_ge
  Dreggference.VaultInvariants.rolling_partial_fill_conserves_order
  Dreggference.VaultInvariants.rolling_partial_fill_no_rounding_loss
  Dreggference.VaultInvariants.tooth_pool5_over_withdrawal_rejected
  Dreggference.VaultInvariants.tooth_partial_fill_underpayment_aborts_tx
  Dreggference.VaultInvariants.tooth_partial_fill_overfill_rejected
  Dreggference.VaultInvariants.tooth_unpaired_flash_begin_aborts_tx
  Dreggference.VaultInvariants.TraceCollision.intro
  Dreggference.VaultInvariants.note5_unique_nullifier_per_leaf
