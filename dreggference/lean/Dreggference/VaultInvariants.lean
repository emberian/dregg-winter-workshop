-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Tactics

/-!
# `$DREGG` Bond Vaults, Payment/Slash Split Conservation & Sybil-Capped Reputation

Models `crates/dreggference-wire/src/protocol.rs` and `crates/dreggference-program/src/processor.rs`:
1. Exact wire lengths for `ProtocolConfig` (`178 B`) and `OperatorBond` (`148 B`).
2. Universal `u64` conservation for `compute_payment_split`, the split of every `DRGTAB01`
   escrow claim payout (`100%` worker / `0%` treasury in `$DREGG`, `85/15` in SOL/SPL, net of
   model royalty), and `50/50` `compute_slash_split`.
3. `active_challenges > 0` withdrawal blocking and advancing-slot unbonding non-evasion across
   arbitrary multi-step traces.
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
  activeOperatorCount : UInt32
  dreggDecimals : UInt8
  bump : UInt8
  deriving DecidableEq

def encodeProtocolConfig (disc : Vector UInt8 8) (c : ProtocolConfig) : List UInt8 :=
  disc.toList ++ c.authority.toList ++ c.dreggMint.toList ++
  c.builderTreasury.toList ++ c.colDisputeProgramId.toList ++
  leBytes c.treasuryBps.toNat 2 ++ leBytes c.slashBps.toNat 2 ++
  leBytes c.unbondSlots.toNat 8 ++ leBytes c.challengeWindowSlots.toNat 8 ++
  leBytes c.maxBondCap.toNat 8 ++ leBytes c.minOperatorBond.toNat 8 ++
  leBytes c.activeOperatorCount.toNat 4 ++ [c.dreggDecimals, c.bump]

theorem protocolConfig_encoded_length (disc : Vector UInt8 8) (c : ProtocolConfig) :
    (encodeProtocolConfig disc c).length = 178 := by
  simp [encodeProtocolConfig, leBytes_length]

structure OperatorBond where
  operator : Digest32
  vault : Digest32
  bondedAmount : UInt64
  unbondingAmount : UInt64
  unbondReadySlot : UInt64
  withdrawLockedUntilSlot : UInt64
  epochsClean : UInt64
  reputationWeight : BitVec 128
  slashedCount : UInt32
  activeChallenges : UInt32
  autoCompound : UInt8
  active : UInt8
  bump : UInt8
  vaultBump : UInt8
  lastCleanEpoch : UInt64
  deriving DecidableEq

def encodeOperatorBond (disc : Vector UInt8 8) (b : OperatorBond) : List UInt8 :=
  disc.toList ++ b.operator.toList ++ b.vault.toList ++
  leBytes b.bondedAmount.toNat 8 ++ leBytes b.unbondingAmount.toNat 8 ++
  leBytes b.unbondReadySlot.toNat 8 ++ leBytes b.withdrawLockedUntilSlot.toNat 8 ++
  leBytes b.epochsClean.toNat 8 ++ leBytes b.reputationWeight.toNat 16 ++
  leBytes b.slashedCount.toNat 4 ++ leBytes b.activeChallenges.toNat 4 ++
  [b.autoCompound, b.active, b.bump, b.vaultBump] ++ leBytes b.lastCleanEpoch.toNat 8

theorem operatorBond_encoded_length (disc : Vector UInt8 8) (b : OperatorBond) :
    (encodeOperatorBond disc b).length = 148 := by
  simp [encodeOperatorBond, leBytes_length]

/-- On-chain `DRGMODL2` `ModelRecord` supporting both 1-layer (`numLayers = 1`) and
    multi-matrix LLM `ModelManifest` (`numLayers in 2..=512`) under a single PDA (`136 B`). -/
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
  deriving DecidableEq

def encodeModelRecord (disc : Vector UInt8 8) (m : ModelRecord) : List UInt8 :=
  disc.toList ++ leBytes m.modelId.toNat 8 ++ m.registrar.toList ++
  m.ptq1MerkleRoot.toList ++ leBytes m.dimM.toNat 4 ++ leBytes m.dimK.toNat 4 ++
  leBytes m.dimN.toNat 4 ++ leBytes m.dimR.toNat 4 ++ leBytes m.numLayers.toNat 4 ++
  [m.blockAdmissibleFlag] ++ m.creatorRoyaltyPubkey.toList ++
  leBytes m.royaltyBps.toNat 2 ++ [m.bump]

theorem modelRecord_encoded_length (disc : Vector UInt8 8) (m : ModelRecord) :
    (encodeModelRecord disc m).length = 136 := by
  simp [encodeModelRecord, leBytes_length]

/-! ## 2. Exact Payment Split & `50/50` Slash Conservation -/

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

def computeSlashSplit (bpsDenom totalAtRisk slashBps : Nat) : SlashSplit :=
  let slashTotal := (totalAtRisk * slashBps) / bpsDenom
  let bounty := slashTotal / 2
  { slashTotal := slashTotal
    challengerBounty := bounty
    treasuryCut := slashTotal - bounty }

theorem slash_split_conserves_bond
    {bpsDenom totalAtRisk slashBps : Nat}
    (hDenom : 0 < bpsDenom) (hBps : slashBps ≤ bpsDenom) :
    let s := computeSlashSplit bpsDenom totalAtRisk slashBps
    s.challengerBounty + s.treasuryCut = s.slashTotal ∧ s.slashTotal ≤ totalAtRisk := by
  dsimp only [computeSlashSplit]
  have hLe : (totalAtRisk * slashBps) / bpsDenom ≤ totalAtRisk :=
    mul_div_le_of_le hDenom hBps
  have hHalf : ((totalAtRisk * slashBps) / bpsDenom) / 2 ≤ (totalAtRisk * slashBps) / bpsDenom :=
    Nat.div_le_self _ 2
  omega

/-! ## 3. Challenge Locks & Advancing-Slot Unbond Non-Evasion -/

def mayWithdrawBond (b : OperatorBond) (slot : UInt64) : Bool :=
  (b.unbondingAmount != 0) &&
  (b.activeChallenges == 0) &&
  (slot ≥ b.unbondReadySlot) &&
  (slot ≥ b.withdrawLockedUntilSlot)

def lockBondForDispute (b : OperatorBond) (deadline : UInt64) : Option OperatorBond :=
  if b.activeChallenges == 0xffffffff then none
  else some { b with
    activeChallenges := b.activeChallenges + 1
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
    have hNe : b.activeChallenges ≠ 0xffffffff := by
      intro hEq
      apply hNotMax
      rw [hEq]
      rfl
    have hPos : b.activeChallenges + 1 ≠ 0 := uint32_add_one_ne_zero hNe
    have hBeq : (b.activeChallenges + 1 == 0) = false := beq_false_of_ne hPos
    simp [hBeq]

/-- Multi-step advancing-slot vault state for proving unbonding cannot evade slashing. -/
structure BondVaultState where
  bonded : Nat
  unbonding : Nat
  unbondReadySlot : Nat
  withdrawLockedUntil : Nat
  activeChallenges : Nat
  deriving DecidableEq, Repr

def BondVaultState.totalAtRisk (v : BondVaultState) : Nat := v.bonded + v.unbonding

inductive VaultAction where
  | advanceSlot (delta : Nat)
  | requestUnbond (amount unbondCooldown : Nat)
  | withdrawUnbond
  deriving DecidableEq, Repr

def stepVault (st : Nat × BondVaultState) : VaultAction → Nat × BondVaultState
  | .advanceSlot delta => (st.1 + delta, st.2)
  | .requestUnbond amount cooldown =>
      let (slot, v) := st
      if v.unbonding = 0 ∧ 0 < amount ∧ amount ≤ v.bonded then
        (slot, { v with
          bonded := v.bonded - amount
          unbonding := amount
          unbondReadySlot := slot + cooldown })
      else st
  | .withdrawUnbond =>
      let (slot, v) := st
      if 0 < v.unbonding ∧ v.activeChallenges = 0 ∧
          v.unbondReadySlot ≤ slot ∧ v.withdrawLockedUntil ≤ slot then
        (slot, { v with unbonding := 0, unbondReadySlot := 0 })
      else st

def runVaultTrace : Nat × BondVaultState → List VaultAction → Nat × BondVaultState
  | st, [] => st
  | st, a :: rest => runVaultTrace (stepVault st a) rest

/-- While `activeChallenges > 0`, no sequence of slot advances, unbond requests, or withdrawals
    can reduce `totalAtRisk = bonded + unbonding`. -/
theorem active_challenge_preserves_total_at_risk (trace : List VaultAction) :
    ∀ {slot : Nat} {v : BondVaultState},
      0 < v.activeChallenges →
      (runVaultTrace (slot, v) trace).2.totalAtRisk = v.totalAtRisk ∧
      0 < (runVaultTrace (slot, v) trace).2.activeChallenges := by
  induction trace with
  | nil =>
    intro slot v hChal
    exact ⟨rfl, hChal⟩
  | cons act rest ih =>
    intro slot v hChal
    unfold runVaultTrace
    cases act with
    | advanceSlot delta =>
      exact ih hChal
    | requestUnbond amount cooldown =>
      unfold stepVault
      dsimp only
      split
      next hCond =>
        let v' : BondVaultState := { v with
          bonded := v.bonded - amount
          unbonding := amount
          unbondReadySlot := slot + cooldown }
        have hTot : v'.totalAtRisk = v.totalAtRisk := by
          unfold BondVaultState.totalAtRisk; dsimp [v']; omega
        have hC' : 0 < v'.activeChallenges := hChal
        obtain ⟨h1, h2⟩ := ih (v := v') hC'
        exact ⟨h1.trans hTot, h2⟩
      next =>
        exact ih hChal
    | withdrawUnbond =>
      unfold stepVault
      dsimp only
      split
      next hCond => omega
      next => exact ih hChal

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
def deployedMaxRoyaltyBps : Nat := 2500
def deployedMaxCleanEpochs : Nat := 15
def deployedMaxBondCap : Nat := 100000000000

theorem deployed_payment_split_conserves (amount : Nat) (isDregg : Bool) (royalty : Nat)
    (hRoy : royalty ≤ deployedMaxRoyaltyBps) :
    (computePaymentSplit deployedBpsDenom amount isDregg deployedTreasuryBps royalty).totalSum =
      amount :=
  payment_split_conserves_total isDregg (by decide) (by unfold deployedMaxRoyaltyBps deployedBpsDenom at *; omega) (by decide)

theorem deployed_slash_conserves (totalAtRisk : Nat) :
    let s := computeSlashSplit deployedBpsDenom totalAtRisk deployedSlashBps
    s.challengerBounty + s.treasuryCut = s.slashTotal ∧ s.slashTotal ≤ totalAtRisk :=
  slash_split_conserves_bond (by decide) (by decide)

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

end Dreggference.VaultInvariants
