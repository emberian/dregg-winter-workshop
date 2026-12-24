import Aikwua.EnvelopeDescriptor
import Aikwua.AntiKleptoPq
import Dsig.Prelude.CollisionIn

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

set_option autoImplicit false

/-- Fixed batch length per epoch: 128 samples = 256 bytes = 32 words = 4 hash blocks. -/
def batchSamples : Nat := 128
def batchBlocks : Nat := 4

/-- Private meter state at the end of an epoch. -/
structure MeterState where
  meterId : Nat
  epoch : Nat
  totalEnergy : Nat
  totalHighLinks : Nat
  enrolledPkLeaf : Digest
  salt : List (BitVec 64)
  deriving DecidableEq, Repr

/-- The counters fit in a word, and the leaf is a digest. -/
def MeterState.Inv (s : MeterState) : Prop :=
  s.meterId < 2 ^ 64 ∧ s.epoch < 2 ^ 64 ∧ s.totalEnergy < 2 ^ 64 ∧ s.totalHighLinks < 2 ^ 64 ∧
    s.enrolledPkLeaf.length = 4

def stateInput (s : MeterState) : Query :=
  (stateTag, [BitVec.ofNat 64 s.meterId, BitVec.ofNat 64 s.epoch, BitVec.ofNat 64 s.totalEnergy,
    BitVec.ofNat 64 s.totalHighLinks] ++ s.enrolledPkLeaf ++ s.salt)

/-- The state commitment `S_e`. -/
def stateCommit (s : MeterState) : Digest := tsHash (stateInput s)

theorem stateInput_inj {s s' : MeterState} (hs : s.Inv) (hs' : s'.Inv) (h : stateInput s = stateInput s') : s = s' := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := hs
  obtain ⟨b1, b2, b3, b4, b5⟩ := hs'
  have h := congrArg Prod.snd h
  simp only [stateInput, List.cons_append, List.nil_append, List.cons.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have nat : ∀ {a b : Nat}, a < 2 ^ 64 → b < 2 ^ 64 → BitVec.ofNat 64 a = BitVec.ofNat 64 b → a = b := by
    intro a b ha hb e
    have := congrArg BitVec.toNat e
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  obtain ⟨h5, h6⟩ := List.append_inj h5 (a5.trans b5.symm)
  cases s; cases s'
  simp only [MeterState.mk.injEq]
  exact ⟨nat a1 b1 h1, nat a2 b2 h2, nat a3 b3 h3, nat a4 b4 h4, h5, h6⟩

/-- **A state commitment opens to one state**, or the two states' hash inputs collide. -/
theorem stateCommit_binding {s s' : MeterState} (hs : s.Inv) (hs' : s'.Inv) (h : stateCommit s = stateCommit s') :
    s = s' ∨ Dsig.CollisionIn tsHash [stateInput s, stateInput s'] := by
  by_cases e : stateInput s = stateInput s'
  · exact .inl (stateInput_inj hs hs' e)
  · exact .inr (.intro (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..)) e h)

/-- Unique anti-rollback epoch nullifier binding `(meterId, epoch, sk, prevSalt)`. -/
def epochNullifier (meterId epoch : Nat) (sk prevSalt : List (BitVec 64)) : Digest :=
  tsHash (nullifierTag, [BitVec.ofNat 64 meterId, BitVec.ofNat 64 epoch] ++ sk ++ prevSalt)

/-- Four samples as the eight bytes of a little-endian word. -/
def packWord (s0 s1 s2 s3 : Sample) : BitVec 64 :=
  BitVec.ofNat 64 (s0.power.toNat + 2 ^ 8 * s0.link.toNat + 2 ^ 16 * s1.power.toNat + 2 ^ 24 * s1.link.toNat +
    2 ^ 32 * s2.power.toNat + 2 ^ 40 * s2.link.toNat + 2 ^ 48 * s3.power.toNat + 2 ^ 56 * s3.link.toNat)

/-- Word `k` of a batch: samples `4k .. 4k+3`, zero past the end. -/
def batchWord (ss : List Sample) (k : Nat) : BitVec 64 :=
  let at_ := fun j => ss.getD (4 * k + j) ⟨0, 0⟩
  packWord (at_ 0) (at_ 1) (at_ 2) (at_ 3)

/-- The batch commitment: a chain of four hashes from `(meterId, epoch, 0, 0)`, eight words each. -/
def batchChain (meterId epoch : Nat) (words : Nat → BitVec 64) : Nat → Digest
  | 0 => [BitVec.ofNat 64 meterId, BitVec.ofNat 64 epoch, 0#64, 0#64]
  | k + 1 => tsHash (batchTag, batchChain meterId epoch words k ++ (List.range 8).map fun j => words (8 * k + j))

def batchCommit (meterId epoch : Nat) (ss : List Sample) : Digest :=
  batchChain meterId epoch (batchWord ss) batchBlocks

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
  enrolledPkLeaf : Digest
  hostNonceCommit : Digest
  prevStateCommit : Digest
  nextStateCommit : Digest
  nullifier : Digest
  attestationCommit : Digest
  deriving DecidableEq, Repr

/-- Explicit witness extracted from a satisfying trace (`StateChainSlab.extract`). -/
structure ExtractedTransition where
  samples : List Sample
  prevState : MeterState
  nextState : MeterState
  meterKey : EnrolledMeterKey
  deriving DecidableEq, Repr

/-- Complete semantic specification checked for `StateChainPublic` and an explicitly extracted
`ExtractedTransition`. `Aikwua.StateChainSlab.stateChain_sound` proves it of the transition it reads off
a satisfying trace. -/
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
    epochNullifier pub.meterId pub.epoch ex.meterKey.sk ex.prevState.salt = pub.nullifier
  attestationEq :
    coCommittedAttest ex.meterKey.sk pub.hostNonceCommit
      (batchCommit pub.meterId pub.epoch ex.samples) pub.epoch pub.meterId = pub.attestationCommit

/-- **The meter chooses the next salt freely**: a transition that is valid with one salt is valid with any
other, for the same samples, key and totals, and only the published `nextStateCommit` changes with it. So
the public statement of one batch is not unique: a meter that means to leak can try salts until the
commitment says something. A salt computed from the key, the host's nonce and the epoch would leave one
statement for each batch. -/
theorem next_salt_is_free {pub : StateChainPublic} {ex : ExtractedTransition} (h : StateChainSpec pub ex)
    (salt : List (BitVec 64)) :
    StateChainSpec { pub with nextStateCommit := stateCommit { ex.nextState with salt := salt } }
      { ex with nextState := { ex.nextState with salt := salt } } :=
  ⟨h.samplesLen, h.withinEnvelope, h.meterIdPrev, h.meterIdNext, h.meterIdKey, h.pkLeafPrev,
    h.pkLeafNext, h.pkLeafValid, h.epochStep, h.energyStep, h.highLinksStep, h.energyBudget,
    h.highLinksBudget, h.prevCommitEq, rfl, h.nullifierEq, h.attestationEq⟩

/-- Genesis state at epoch 0 with zero cumulative energy and zero cumulative high-link intervals. -/
def genesisState (meterId : Nat) (pkLeaf : Digest) (salt : List (BitVec 64)) : MeterState where
  meterId := meterId
  epoch := 0
  totalEnergy := 0
  totalHighLinks := 0
  enrolledPkLeaf := pkLeaf
  salt := salt

/-- Multi-epoch chain relation: every step satisfies `StateChainSpec`, consecutive steps match on
`prevState = prev.nextState` (what equal state commitments give, `stateCommit_binding`), and the chain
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
    (meterId : Nat) (pkLeaf : Digest) (salt : List (BitVec 64))
    (chain : List (StateChainPublic × ExtractedTransition)) (finalSt : MeterState)
    (hchain : MultiEpochChain (genesisState meterId pkLeaf salt) chain finalSt) :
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
