import Aikwua.EnvelopeDescriptor
import Aikwua.AntiKleptoPq

/-! # `Aikwua.StateChain`: Hiding Cumulative Telemetry State Chain Specification

Defines the semantic specification of Aikwua's hiding cumulative state-chain transition `S_{e-1} -> S_e`:

* **Private witness:** 128 telemetry samples `(power_i, link_i)`, previous cumulative totals
  `(prevEnergy, prevHighLinks)` and blinding salts, pre-enrolled meter key preimage
  `(tr, Com(A), t_1, sk)`, and next blinding salt.
* **Public statement:** `meterId`, `epoch`, `maxTotalEnergy`, `maxTotalHighLinks`,
  `enrolledPkLeaf`, `hostNonceCommit`, `prevStateCommit`, `nextStateCommit`, `epochNullifier`,
  and `attestationCommit`. No raw sample, batch energy, or signature preimage appears in public
  inputs.
* **Multi-epoch chain induction (`stateChain_multi_epoch_sound`):** chaining valid transitions
  across epochs `0 → 1 → ... → E` guarantees that every epoch's private batch satisfied
  `Within demoParams`, cumulative energy equals the exact sum across all epochs and stays within
  `maxTotalEnergy`, cumulative high-link intervals equal the exact count across all epochs and stay
  within `maxTotalHighLinks`, and epoch counters advance strictly by `+1` without wraparound.
-/

namespace Aikwua.StateChain

open Aikwua.Envelope
open Aikwua.AntiKleptoPq
open Dsig.Piop (p61)

set_option autoImplicit false

/-- Fixed batch length per epoch: 128 samples = 256 bytes = 64 packed 32-bit limbs = 8 Poseidon2
sponge absorptions. -/
def batchSamples : Nat := 128
def batchBytes : Nat := 256
def batchLimbs : Nat := 64
def spongeBlocks : Nat := 8

/-- Private meter state at the end of an epoch. -/
structure MeterState where
  meterId : Nat
  epoch : Nat
  totalEnergy : Nat
  totalHighLinks : Nat
  enrolledPkLeaf : List Nat
  salt0 : Nat
  salt1 : Nat
  deriving DecidableEq, Repr

/-- Poseidon2 state commitment `S_e`. -/
def stateCommit (s : MeterState) : List Nat :=
  poseidonHashNat
    [domState, s.meterId, s.epoch, s.totalEnergy, s.totalHighLinks,
     s.enrolledPkLeaf.getD 0 0, s.enrolledPkLeaf.getD 1 0,
     s.enrolledPkLeaf.getD 2 0, s.enrolledPkLeaf.getD 3 0,
     s.salt0, s.salt1, 0]

/-- Unique anti-rollback epoch nullifier binding `(meterId, epoch, sk, prevSalt)`. -/
def epochNullifier (meterId epoch sk0 sk1 prevSalt0 prevSalt1 : Nat) : List Nat :=
  poseidonHashNat
    [domNullifier, meterId, epoch, sk0, sk1, prevSalt0, prevSalt1, 0, 0, 0, 0, 0]

/-- Pack 4 bytes `[b0, b1, b2, b3]` into a single little-endian 32-bit field limb (`< 2^32 < p61`). -/
def pack4BytesLE (b0 b1 b2 b3 : Nat) : Nat :=
  b0 + 256 * b1 + 65536 * b2 + 16777216 * b3

/-- Split a 256-byte list into 64 packed 32-bit little-endian limbs. -/
def packBatchLimbs (bytes : List Nat) : List Nat :=
  (List.range batchLimbs).map fun c =>
    pack4BytesLE
      (bytes.getD (4 * c) 0)
      (bytes.getD (4 * c + 1) 0)
      (bytes.getD (4 * c + 2) 0)
      (bytes.getD (4 * c + 3) 0)

/-- 8-permutation Poseidon2 sponge committing all 64 packed 32-bit batch limbs (256 bytes). -/
def batchCommitFromLimbs (meterId epoch : Nat) (limbs : List Nat) : List Nat :=
  let init := [domBatch, meterId % p61, epoch % p61, 0]
  (List.range spongeBlocks).foldl (fun h k =>
    poseidonHashNat
      [h.getD 0 0, h.getD 1 0, h.getD 2 0, h.getD 3 0,
       limbs.getD (8 * k) 0, limbs.getD (8 * k + 1) 0,
       limbs.getD (8 * k + 2) 0, limbs.getD (8 * k + 3) 0,
       limbs.getD (8 * k + 4) 0, limbs.getD (8 * k + 5) 0,
       limbs.getD (8 * k + 6) 0, limbs.getD (8 * k + 7) 0])
    init

/-- Batch commitment directly over `Sample`s (`encode ss` mapped to `Nat`). -/
def batchCommit (meterId epoch : Nat) (ss : List Sample) : List Nat :=
  batchCommitFromLimbs meterId epoch (packBatchLimbs ((encode ss).map UInt8.toNat))

/-- Total energy (sum of power readings) of a batch of samples. -/
def batchEnergy (ss : List Sample) : Nat :=
  ss.foldl (fun acc s => acc + s.power.toNat) 0

/-- Count of high-interconnect intervals (`link > demoParams.linkHigh = 64`) in a batch. -/
def batchHighLinks (ss : List Sample) : Nat :=
  ss.foldl (fun acc s => acc + if demoParams.linkHigh < s.link.toNat then 1 else 0) 0

/-- Public statement of one hiding cumulative state-chain transition `S_{e-1} -> S_e`. -/
structure StateChainPublic where
  meterId : Nat
  epoch : Nat
  maxTotalEnergy : Nat
  maxTotalHighLinks : Nat
  enrolledPkLeaf : List Nat
  hostNonceCommit : List Nat
  prevStateCommit : List Nat
  nextStateCommit : List Nat
  nullifier : List Nat
  attestationCommit : List Nat
  deriving DecidableEq, Repr

/-- Explicit witness extracted from a satisfying PIOP assignment (`extractStateChainWitness`). -/
structure ExtractedTransition where
  samples : List Sample
  prevState : MeterState
  nextState : MeterState
  meterKey : EnrolledMeterKey
  deriving DecidableEq, Repr

/-- Complete semantic specification checked for `StateChainPublic` and an explicitly extracted
`ExtractedTransition`. Stated without bare existentials so `StateChainDescriptor.lean` proves
`StateChainSpec pub (extractStateChainWitness pub w)`. -/
structure StateChainSpec (pub : StateChainPublic) (ex : ExtractedTransition) : Prop where
  samplesLen : ex.samples.length = batchSamples
  withinEnvelope : Within demoParams ex.samples
  meterIdPrev : ex.prevState.meterId = pub.meterId
  meterIdNext : ex.nextState.meterId = pub.meterId
  meterIdKey : ex.meterKey.meterId = pub.meterId
  pkLeafPrev : ex.prevState.enrolledPkLeaf = pub.enrolledPkLeaf
  pkLeafNext : ex.nextState.enrolledPkLeaf = pub.enrolledPkLeaf
  pkLeafValid : enrolledPkLeaf ex.meterKey = pub.enrolledPkLeaf
  epochStep : pub.epoch = ex.prevState.epoch + 1 ∧ ex.nextState.epoch = pub.epoch
  energyStep : ex.nextState.totalEnergy = ex.prevState.totalEnergy + batchEnergy ex.samples
  highLinksStep : ex.nextState.totalHighLinks = ex.prevState.totalHighLinks + batchHighLinks ex.samples
  energyBudget : ex.nextState.totalEnergy ≤ pub.maxTotalEnergy
  highLinksBudget : ex.nextState.totalHighLinks ≤ pub.maxTotalHighLinks
  prevCommitEq : stateCommit ex.prevState = pub.prevStateCommit
  nextCommitEq : stateCommit ex.nextState = pub.nextStateCommit
  nullifierEq :
    epochNullifier pub.meterId pub.epoch ex.meterKey.sk0 ex.meterKey.sk1
      ex.prevState.salt0 ex.prevState.salt1 = pub.nullifier
  attestationEq :
    coCommittedAttest ex.meterKey.sk0 ex.meterKey.sk1 pub.hostNonceCommit
      (batchCommit pub.meterId pub.epoch ex.samples) pub.epoch pub.meterId = pub.attestationCommit

/-- Genesis state at epoch 0 with zero cumulative energy and zero cumulative high-link intervals. -/
def genesisState (meterId : Nat) (pkLeaf : List Nat) (salt0 salt1 : Nat) : MeterState where
  meterId := meterId
  epoch := 0
  totalEnergy := 0
  totalHighLinks := 0
  enrolledPkLeaf := pkLeaf
  salt0 := salt0
  salt1 := salt1

/-- Multi-epoch chain relation: every step satisfies `StateChainSpec`, consecutive steps match on
`prevState = prev.nextState` (up to Poseidon2 collision resistance on `stateCommit`), and the chain
starts at `genesis`. -/
def MultiEpochChain (genesis : MeterState) :
    List (StateChainPublic × ExtractedTransition) → MeterState → Prop
  | [], st => st = genesis
  | (pub, ex) :: rest, st =>
      ∃ mid,
        MultiEpochChain genesis rest mid ∧
        ex.prevState = mid ∧
        StateChainSpec pub ex ∧
        st = ex.nextState

/-- Multi-epoch cumulative accounting theorem: across any chain of `k` verified transitions starting
from `genesis` (epoch 0, energy 0, high links 0), every epoch's private batch stayed `Within
demoParams`, final epoch equals `k`, final cumulative energy equals the sum of all `k` batches'
energy, and final high-link count equals the sum of all `k` batches' high-link intervals. -/
theorem stateChain_multi_epoch_sound
    (meterId : Nat) (pkLeaf : List Nat) (s0 s1 : Nat)
    (chain : List (StateChainPublic × ExtractedTransition)) (finalSt : MeterState)
    (hchain : MultiEpochChain (genesisState meterId pkLeaf s0 s1) chain finalSt) :
    finalSt.meterId = meterId ∧
    finalSt.epoch = chain.length ∧
    finalSt.totalEnergy = (chain.map fun p => batchEnergy p.2.samples).sum ∧
    finalSt.totalHighLinks = (chain.map fun p => batchHighLinks p.2.samples).sum ∧
    (∀ p ∈ chain, Within demoParams p.2.samples ∧
                  p.2.nextState.totalEnergy ≤ p.1.maxTotalEnergy ∧
                  p.2.nextState.totalHighLinks ≤ p.1.maxTotalHighLinks) := by
  induction chain generalizing finalSt with
  | nil =>
    simp only [MultiEpochChain] at hchain
    subst hchain
    refine ⟨rfl, rfl, rfl, rfl, fun _ h => by cases h⟩
  | cons hd tl ih =>
    obtain ⟨pub, ex⟩ := hd
    simp only [MultiEpochChain] at hchain
    obtain ⟨mid, htl, hprev, hspec, hfin⟩ := hchain
    subst hfin
    obtain ⟨hmidId, hmidEp, hmidEn, hmidHi, hmidAll⟩ := ih mid htl
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hspec.meterIdNext, ← hspec.meterIdPrev, hprev, hmidId]
    · rw [hspec.epochStep.2, hspec.epochStep.1, hprev, hmidEp]; simp
    · rw [hspec.energyStep, hprev, hmidEn]; simp [Nat.add_comm]
    · rw [hspec.highLinksStep, hprev, hmidHi]; simp [Nat.add_comm]
    · intro p hp
      cases hp with
      | head => exact ⟨hspec.withinEnvelope, hspec.energyBudget, hspec.highLinksBudget⟩
      | tail _ hmem => exact hmidAll p hmem

end Aikwua.StateChain
