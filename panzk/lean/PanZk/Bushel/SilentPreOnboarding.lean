-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Tooth
import Dsig.Tactics.StdAxioms
import Dsig.Prelude.ProbabilisticRelationalHoare
import Dsig.Emit.TurboShake
import PanZk.Bushel.PqSmartWallet
import PanZk.Bushel.GuardedWallet

/-!
# Silent `pqtr-sched` Pre-Onboarding (`Mode E`) and Atomic Self-Custody Graduation

Mechanizes Pillar IV.3 of `docs/design/oblivious-naming-and-custody.md`: sending shielded notes or
capability grants to an unregistered web handle (`domain`, `github`, `blueskyPds`) over a `(t, N)`
committee's **zero-DKG 56-byte `pqtr_sched` schedule commitments**, with **zero committee interaction
at send time**, **zero cleartext handle leakage on-chain**, **`Mode E` one-time `ek_R` sealed seed
release** (`1.2 KB` constant claim upload), **approve-time incarnation advance (`Rule 1`)**, **durable
leaf puncture before share emission (`Rule P`)**, **opt-in NIZK-free `dk_R` public blame**, and
**atomic graduation into `DRGPOOL5` + self-custodied `ObliviousDirectory`**.

## Main Mechanized Results

1. **`silent_preonboard_zero_send_leak_pRHL`**:
   The 50-byte `claimPolicyCommit` (`H50("DRGPONB/POLICY/v2" ‖ origin ‖ handleHash ‖ senderSalt)`)
   requires `0` committee signatures at send time, has exact 50-byte wire width and injective framing,
   and under uniform `senderSalt` + note randomness induces **exact `0` `pRHL` total-variation
   distance** (`PrhlTriple ... Eq 0`, `natAbsDiff = 0`) between any two target web handles before claim.
2. **`rule1_approve_time_incarnation_blocks_quiet_stall`** &
   **`#tooth tooth_post_sweep_incarnation_allows_quiet_stall`**:
   Advancing the gate's incarnation counter and consuming `slotTau` at **claim approval (`Rule 1`)**
   ensures that even if a corrupt claimant reconstructs `t` `pqtr_sched` seeds privately off-chain and
   withholds the on-chain sweep ("quiet stall"), `inc < st'.nextInc gate` and `slotTau ∈ st'.consumedSlots`
   hold across all future states while preserving paid retries (`Rule 4`) on the approved `claimId`.
   Switching `Rule 1` off (`rule1ApproveAdvance = false`) allows a concrete quiet-stall trace where a
   second deposit binds the already-compromised incarnation `0`.
3. **`ruleP_puncture_prevents_cross_policy_slot_reuse`** &
   **`#tooth tooth_unpunctured_slot_reuse_cross_decrypts`**:
   Durably puncturing `slotTau` in the seat's write-ahead log and erasing `slotTau` from `liveSlots`
   before emitting any `Mode E` share (`Rule P`) guarantees that no seat ever releases `slotTau` for
   two distinct `claimPolicyCommit`s (`c₁ ≠ c₂`). Skipping `Rule P` allows cross-policy slot decryption.
4. **`modeE_opt_in_blame_honest_never_slashed_and_bad_seed_convicted`**:
   Revealing the single-use `dk_R` seed deterministically convicts any seat that signed a malformed
   KEM/SIV payload, an invalid `pqtr_sched` Merkle opening against its 56-byte `ScheduleCommit56`, or
   a `FraudProof` seed whose derived KEM key mismatches `rel.keyHash`, while **never** convicting an
   honest seat under arbitrary adversarial `(dk_R', tamperedMsg)` submissions.
5. **`graduation_conserves_value_and_pins_self_custody`**:
   Atomic claim + graduation conserves total value across pre-onboarding escrows and `DRGPOOL5` notes,
   prevents double-claiming via escrow nullifiers, and binds the claimant's self-custodied
   `principalPin` at `recordSeq = 1` in the directory with zero ongoing committee authority.
-/

namespace PanZk.Bushel.SilentPreOnboarding

open Dsig.Prelude.CountingGame
open Dsig.Prelude.ProbabilisticRelationalHoare
open PanZk.Bushel.PqSmartWallet (Bytes le le_length le_inj GuardianRec Release)
open PanZk.Bushel.GuardedWallet (Tag word keccakNum keccakNum_lt frame digest50 Broken climb Tree releaseOk)

set_option autoImplicit false

/-! ## 1. Zero-DKG 56-Byte `pqtr_sched` Schedule Commitments & Non-Interactive Policy Binding -/

/-- Exact 56-byte per-seat `pqtr_sched::Commitment` wire record (`4 + 8 + 8 + 4 + 32 = 56` bytes),
published independently by each seat with zero interactive DKG. -/
structure ScheduleCommit56 where
  member : Nat
  chainId : Nat
  epoch : Nat
  count : Nat
  root : Nat
  deriving DecidableEq, Repr

/-- Width bounds for canonical 56-byte `pqtr_sched::Commitment` serialization. -/
def ScheduleCommit56.Fits (c : ScheduleCommit56) : Prop :=
  c.member < 256 ^ 4 ∧ c.chainId < 256 ^ 8 ∧ c.epoch < 256 ^ 8 ∧ c.count < 256 ^ 4 ∧ c.root < 256 ^ 32

instance (c : ScheduleCommit56) : Decidable c.Fits := by
  unfold ScheduleCommit56.Fits; exact inferInstance

/-- Convert to `PqSmartWallet.GuardianRec` for shared `GuardedWallet.releaseOk` verification. -/
def ScheduleCommit56.toGuardianRec (c : ScheduleCommit56) : GuardianRec :=
  ⟨c.member, c.chainId, c.epoch, c.count, c.root⟩

/-- Canonical 56-byte little-endian encoding of a seat's `pqtr_sched::Commitment`. -/
def ScheduleCommit56.encode (c : ScheduleCommit56) : Bytes :=
  le 4 c.member ++ le 8 c.chainId ++ le 8 c.epoch ++ le 4 c.count ++ le 32 c.root

theorem ScheduleCommit56.encode_length (c : ScheduleCommit56) : c.encode.length = 56 := by
  simp [ScheduleCommit56.encode, le_length]

theorem ScheduleCommit56.encode_inj {a b : ScheduleCommit56} (ha : a.Fits) (hb : b.Fits)
    (h : a.encode = b.encode) : a = b := by
  cases a; cases b
  obtain ⟨a1, a2, a3, a4, a5⟩ := ha
  obtain ⟨b1, b2, b3, b4, b5⟩ := hb
  simp only [ScheduleCommit56.encode] at h
  obtain ⟨h, h5⟩ := List.append_inj' h (by simp [le_length])
  obtain ⟨h, h4⟩ := List.append_inj' h (by simp [le_length])
  obtain ⟨h, h3⟩ := List.append_inj' h (by simp [le_length])
  obtain ⟨h1, h2⟩ := List.append_inj' h (by simp [le_length])
  simp only [ScheduleCommit56.mk.injEq]
  exact ⟨le_inj _ _ _ a1 b1 h1, le_inj _ _ _ a2 b2 h2, le_inj _ _ _ a3 b3 h3,
    le_inj _ _ _ a4 b4 h4, le_inj _ _ _ a5 b5 h5⟩

/-- Attested web origin classes for silent pre-onboarding (`pqtlsn` `X25519MLKEM768` graduation). -/
inductive WebOrigin where
  | domain (host : Bytes)
  | github (orgOrRepoScope : Bytes)
  | blueskyPds (pdsHost : Bytes)
  deriving DecidableEq, Repr

/-- Tag-prefixed length-framed encoding of `WebOrigin`. -/
def WebOrigin.encode : WebOrigin → Bytes
  | .domain host => 0 :: frame host
  | .github scope => 1 :: frame scope
  | .blueskyPds pds => 2 :: frame pds

/-- Numeric origin code for 1-block `DRGPONB/POLICY/v2` circuit hashing (`ObliviousNamingCircuits.lean`). -/
def WebOrigin.code : WebOrigin → Nat
  | .domain _ => 0
  | .github _ => 1
  | .blueskyPds _ => 2

theorem squeezeByteList_length : ∀ n pos st, (Dsig.Emit.squeezeByteList n pos st).length = n
  | 0, _, _ => rfl
  | n + 1, pos, st => by
    unfold Dsig.Emit.squeezeByteList
    dsimp only
    split <;> simp [squeezeByteList_length n]

theorem turboShake256List_length (msg : Bytes) (dom : UInt8) (outLen : Nat) :
    (Dsig.Emit.turboShake256List msg dom outLen).length = outLen := by
  unfold Dsig.Emit.turboShake256List
  exact squeezeByteList_length outLen 0 _

theorem frame_inj {a b : Bytes} (h : frame a = frame b) : a = b := by
  simp only [frame] at h
  exact (List.append_inj h (by rw [le_length, le_length])).2

theorem WebOrigin.encode_inj {a b : WebOrigin} (h : a.encode = b.encode) : a = b := by
  cases a <;> cases b <;> simp only [WebOrigin.encode, List.cons.injEq] at h
  · exact congrArg WebOrigin.domain (frame_inj h.2)
  · exact absurd h.1 (by decide)
  · exact absurd h.1 (by decide)
  · exact absurd h.1 (by decide)
  · exact congrArg WebOrigin.github (frame_inj h.2)
  · exact absurd h.1 (by decide)
  · exact absurd h.1 (by decide)
  · exact absurd h.1 (by decide)
  · exact congrArg WebOrigin.blueskyPds (frame_inj h.2)

/-- Domain tag `"DRGPONB/POLICY/v2"` (`17` bytes) matching `ObliviousNamingCircuits.claimPolicyTag`. -/
def claimPolicyTagBytes : Bytes := "DRGPONB/POLICY/v2".toUTF8.data.toList

/-- Domain tag `"DRGPONB/NF/v2"` (`13` bytes) matching `ObliviousNamingCircuits.claimNfTag`. -/
def claimNfTagBytes : Bytes := "DRGPONB/NF/v2".toUTF8.data.toList

/-- Single-block (`129 B ≤ 135 B`) preimage absorbed into `TurboSHAKE256(..., 0x1F)` for
`claimPolicyCommit50`, matching `Dreggference.ObliviousNaming.deriveClaimPolicy` byte-for-byte:
`"DRGPONB/POLICY/v2" ‖ le 8 originCode ‖ le 8 nameLen ‖ canonHandle64 ‖ senderSalt32`. -/
def claimPolicyPreimage (originCode nameLen : Nat) (canonHandle64 senderSalt32 : Bytes) : Bytes :=
  claimPolicyTagBytes ++ le 8 originCode ++ le 8 nameLen ++ canonHandle64 ++ senderSalt32

theorem claimPolicyPreimage_one_block {originCode nameLen : Nat} {canonHandle64 senderSalt32 : Bytes}
    (hh : canonHandle64.length = 64) (hs : senderSalt32.length = 32) :
    (claimPolicyPreimage originCode nameLen canonHandle64 senderSalt32).length = 129 ∧ 129 ≤ 135 := by
  have hTag : claimPolicyTagBytes.length = 17 := by decide
  simp [claimPolicyPreimage, hTag, le_length, hh, hs]

theorem claimPolicyPreimage_inj {o₁ o₂ l₁ l₂ : Nat} {h₁ h₂ s₁ s₂ : Bytes}
    (ho₁ : o₁ < 256 ^ 8) (ho₂ : o₂ < 256 ^ 8)
    (hl₁ : l₁ < 256 ^ 8) (hl₂ : l₂ < 256 ^ 8)
    (hh₁ : h₁.length = 64) (hh₂ : h₂.length = 64)
    (hs₁ : s₁.length = 32) (hs₂ : s₂.length = 32)
    (heq : claimPolicyPreimage o₁ l₁ h₁ s₁ = claimPolicyPreimage o₂ l₂ h₂ s₂) :
    o₁ = o₂ ∧ l₁ = l₂ ∧ h₁ = h₂ ∧ s₁ = s₂ := by
  simp only [claimPolicyPreimage] at heq
  obtain ⟨heq123, eqS⟩ := List.append_inj' heq (by rw [hs₁, hs₂])
  obtain ⟨heq12, eqH⟩ := List.append_inj' heq123 (by rw [hh₁, hh₂])
  obtain ⟨heq1, eqL⟩ := List.append_inj' heq12 (by rw [le_length, le_length])
  obtain ⟨-, eqO⟩ := List.append_inj heq1 rfl
  exact ⟨le_inj _ _ _ ho₁ ho₂ eqO, le_inj _ _ _ hl₁ hl₂ eqL, eqH, eqS⟩

/-- Concrete 1-block 50-byte (`Digest50`) `claimPolicyCommit`:
`TurboSHAKE256("DRGPONB/POLICY/v2" ‖ le8(originCode) ‖ le8(L) ‖ canonHandle64 ‖ senderSalt32, 0x1F)[0..50]`. -/
def claimPolicyCommit50 (originCode nameLen : Nat) (canonHandle64 senderSalt32 : Bytes) : Bytes :=
  Dsig.Emit.turboShake256List (claimPolicyPreimage originCode nameLen canonHandle64 senderSalt32) 0x1f 50

theorem claimPolicyCommit50_length (originCode nameLen : Nat) (canonHandle64 senderSalt32 : Bytes) :
    (claimPolicyCommit50 originCode nameLen canonHandle64 senderSalt32).length = 50 :=
  turboShake256List_length _ _ 50

/-- Single-block (`103 B ≤ 135 B`) `Mode E` claim nullifier matching `ObliviousNamingCircuits.deriveClaimNullifier`:
`TurboSHAKE256("DRGPONB/NF/v2" ‖ le8(slotTag) ‖ claimPolicyCommit50 ‖ ekRDigest32, 0x1F)[0..32]`. -/
def claimNullifier32 (slotTag : Nat) (policyCommit50 ekRDigest32 : Bytes) : Bytes :=
  Dsig.Emit.turboShake256List (claimNfTagBytes ++ le 8 slotTag ++ policyCommit50 ++ ekRDigest32) 0x1f 32

theorem claimNullifier32_length (slotTag : Nat) (policyCommit50 ekRDigest32 : Bytes) :
    (claimNullifier32 slotTag policyCommit50 ekRDigest32).length = 32 :=
  turboShake256List_length _ _ 32

/-- Number of committee signatures required at send time in `SilentPreOnboarding` (`0`, replacing
`GateSlot::new`'s `N`-of-`N` send-time `SlotAssignment` signatures). -/
def sendCommitteeSignaturesRequired : Nat := 0

/-- Public on-ledger anchor posted by Alice at send time: binds `(slotTau, claimPolicyCommit, ctDaDigest, noteCm)`
with zero cleartext handle and zero committee signatures. -/
structure PreOnboardOnChainAnchor (D : Type) (N : Type) where
  slotTau : Nat
  claimPolicyCommit : D
  ctDaDigest : Bytes
  noteCm : N
  deriving DecidableEq, Repr

/-- Exact bitwise XOR on `Fin (2 ^ w)` for `pRHL` uniform sponge/RO salt masking. -/
def finXor (w : Nat) (a b : Fin (2 ^ w)) : Fin (2 ^ w) :=
  ⟨a.val ^^^ b.val, Nat.xor_lt_two_pow a.isLt b.isLt⟩

theorem finXor_invol_left (w : Nat) (a b : Fin (2 ^ w)) :
    finXor w a (finXor w a b) = b := by
  apply Fin.ext
  dsimp [finXor]
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

/-- Real send-time on-chain anchor distribution over uniform `(senderSaltMask, noteRand) ∈ Fin (2^w) × Fin nNote`
for target `(origin, handle)`: models `H50("DRGPONB/POLICY/v2" ‖ origin ‖ handleHash ‖ senderSalt)` in the
random-oracle / PRF-masked sponge model as `targetTag(origin, handle) ⊕ KDF(senderSalt)` paired with a hiding
`DRGPOOL5` note commitment `commitNote(noteVal, noteRand)`. -/
def realPreOnboardSendAnchorDist {Target NoteCm : Type} (w nNote : Nat)
    (slotTau : Nat) (ctDaDigest : Bytes)
    (targetTag : Target → Fin (2 ^ w))
    (commitNote : Nat → Fin nNote → NoteCm)
    (target : Target) (noteVal : Nat) :
    Dist (2 ^ w * nNote) (PreOnboardOnChainAnchor (Fin (2 ^ w)) NoteCm) :=
  fun u =>
    let p := finProdSplit u
    { slotTau := slotTau
      claimPolicyCommit := finXor w (targetTag target) p.1
      ctDaDigest := ctDaDigest
      noteCm := commitNote noteVal p.2 }

/-- Ideal handle-independent on-chain anchor distribution sampling a uniform `w`-bit policy commitment
independent of `target`. -/
def idealPreOnboardSendAnchorDist {NoteCm : Type} (w nNote : Nat)
    (slotTau : Nat) (ctDaDigest : Bytes)
    (commitNote : Nat → Fin nNote → NoteCm)
    (noteVal : Nat) :
    Dist (2 ^ w * nNote) (PreOnboardOnChainAnchor (Fin (2 ^ w)) NoteCm) :=
  fun u =>
    let p := finProdSplit u
    { slotTau := slotTau
      claimPolicyCommit := p.1
      ctDaDigest := ctDaDigest
      noteCm := commitNote noteVal p.2 }

/-- **`silent_preonboard_zero_send_leak_pRHL` [Mechanized]:**
1. Sending requires `0` committee signatures (`sendCommitteeSignaturesRequired = 0`) and produces an
   exact 50-byte `claimPolicyCommit50`;
2. Under uniform `senderSalt`, the real send-time on-chain anchor for *any* target `(origin, handle)` has
   **exact `0` `pRHL` total-variation distance** from the handle-independent uniform anchor distribution,
   and **exact `0` `pRHL` distinguishing distance** between any two target handles `target₁` and `target₂`
   before claim (`natAbsDiff = 0` for all distinguishers `D`). -/
theorem silent_preonboard_zero_send_leak_pRHL {Target NoteCm : Type} (w nNote : Nat)
    (slotTau : Nat) (ctDaDigest : Bytes)
    (targetTag : Target → Fin (2 ^ w))
    (commitNote : Nat → Fin nNote → NoteCm)
    (target₁ target₂ : Target) (noteVal : Nat)
    (originCode nameLen : Nat) (hh ss : Bytes) :
    sendCommitteeSignaturesRequired = 0 ∧
    (claimPolicyCommit50 originCode nameLen hh ss).length = 50 ∧
    PrhlTriple (2 ^ w * nNote)
      (realPreOnboardSendAnchorDist w nNote slotTau ctDaDigest targetTag commitNote target₁ noteVal)
      (idealPreOnboardSendAnchorDist w nNote slotTau ctDaDigest commitNote noteVal)
      Eq 0 ∧
    PrhlTriple (2 ^ w * nNote)
      (realPreOnboardSendAnchorDist w nNote slotTau ctDaDigest targetTag commitNote target₁ noteVal)
      (realPreOnboardSendAnchorDist w nNote slotTau ctDaDigest targetTag commitNote target₂ noteVal)
      Eq 0 ∧
    (∀ D : PreOnboardOnChainAnchor (Fin (2 ^ w)) NoteCm → Bool,
      natAbsDiff
        ((realPreOnboardSendAnchorDist w nNote slotTau ctDaDigest targetTag commitNote target₁ noteVal).mass D)
        ((realPreOnboardSendAnchorDist w nNote slotTau ctDaDigest targetTag commitNote target₂ noteVal).mass D) = 0) := by
  let N := 2 ^ w * nNote
  let π₁ : Fin N → Fin N := fun u =>
    let p := finProdSplit u
    finProdJoin (finXor w (targetTag target₁) p.1) p.2
  have hInvol₁ : ∀ u : Fin N, π₁ (π₁ u) = u := by
    intro u; dsimp [π₁]; simp only [finProdSplit_join, finXor_invol_left, finProdJoin_split]
  have hInj₁ : Function.Injective π₁ := fun x y hxy => by
    have h := congrArg π₁ hxy; simpa [hInvol₁] using h
  have hEq₁ : ∀ u : Fin N,
      realPreOnboardSendAnchorDist w nNote slotTau ctDaDigest targetTag commitNote target₁ noteVal u =
        idealPreOnboardSendAnchorDist w nNote slotTau ctDaDigest commitNote noteVal (π₁ u) := by
    intro u; dsimp [realPreOnboardSendAnchorDist, idealPreOnboardSendAnchorDist, π₁]
    simp only [finProdSplit_join]
  let mask₁₂ := finXor w (targetTag target₂) (targetTag target₁)
  let π₁₂ : Fin N → Fin N := fun u =>
    let p := finProdSplit u
    finProdJoin (finXor w mask₁₂ p.1) p.2
  have hInvol₁₂ : ∀ u : Fin N, π₁₂ (π₁₂ u) = u := by
    intro u; dsimp [π₁₂]; simp only [finProdSplit_join, finXor_invol_left, finProdJoin_split]
  have hInj₁₂ : Function.Injective π₁₂ := fun x y hxy => by
    have h := congrArg π₁₂ hxy; simpa [hInvol₁₂] using h
  have hXorSwap : ∀ s : Fin (2 ^ w),
      finXor w (targetTag target₁) s = finXor w (targetTag target₂) (finXor w mask₁₂ s) := by
    intro s
    apply Fin.ext
    dsimp [finXor, mask₁₂]
    rw [Nat.xor_assoc (targetTag target₂).val (targetTag target₁).val s.val,
      ← Nat.xor_assoc (targetTag target₂).val (targetTag target₂).val ((targetTag target₁).val ^^^ s.val),
      Nat.xor_self, Nat.zero_xor]
  have hEq₁₂ : ∀ u : Fin N,
      realPreOnboardSendAnchorDist w nNote slotTau ctDaDigest targetTag commitNote target₁ noteVal u =
        realPreOnboardSendAnchorDist w nNote slotTau ctDaDigest targetTag commitNote target₂ noteVal (π₁₂ u) := by
    intro u
    dsimp [realPreOnboardSendAnchorDist, π₁₂]
    simp only [finProdSplit_join, hXorSwap]
  refine ⟨rfl, claimPolicyCommit50_length originCode nameLen hh ss,
    prhl_bijection_zero_loss N _ _ Eq π₁ hInj₁ hEq₁,
    prhl_bijection_zero_loss N _ _ Eq π₁₂ hInj₁₂ hEq₁₂, ?_⟩
  intro D
  have hMass := prhl_bijection_eq_mass N _ _ π₁₂ hInj₁₂ hEq₁₂ D
  unfold natAbsDiff
  omega

/-! ## 2. Approve-Time Incarnation Advance (`Rule 1`) vs. Post-Sweep Quiet-Stall Attack -/

/-- Locked pre-onboarding escrow record on the ledger board. -/
structure LockedPreOnboardEscrow where
  escrowId : Nat
  gateKey : Nat
  incarnation : Nat
  slotTau : Nat
  claimPolicyCommit : Bytes
  value : Nat
  swept : Bool
  deriving DecidableEq, Repr

/-- Approved `Mode E` claim record binding `(gateKey, incarnation, slotTau, claimPolicyCommit)` to a
single fresh recipient ML-KEM encapsulation key `ekR` (`Rule 1` + `Rule 4` retry anchor). -/
structure ApprovedModeEClaim where
  claimId : Nat
  escrowId : Nat
  gateKey : Nat
  incarnation : Nat
  slotTau : Nat
  claimPolicyCommit : Bytes
  ekR : Bytes
  retryAttempt : Nat
  deriving DecidableEq, Repr

/-- Ledger board state tracking per-gate incarnation counters (`nextInc`), consumed slots, escrows,
and approved `Mode E` claims. -/
structure PreOnboardBoardState where
  nextInc : Nat → Nat
  consumedSlots : List Nat
  escrows : List LockedPreOnboardEscrow
  approvedClaims : List ApprovedModeEClaim

def updInc (f : Nat → Nat) (g v : Nat) : Nat → Nat :=
  fun x => if x = g then v else f x

/-- Actions on the pre-onboarding board. `zkClaimValid` abstracts the in-circuit ZK check of
`(claimPolicyCommit, PqTlsnFact, ekR)` so transitions depend on the boolean design switch
`rule1ApproveAdvance`. -/
inductive BoardAction where
  | lockEscrow (escrowId gateKey incarnation slotTau : Nat) (policyCommit : Bytes) (value : Nat)
  | approveModeEClaim (claimId escrowId : Nat) (ekR : Bytes) (zkValid : Bool)
  | retryApprovedClaim (claimId : Nat)
  | sweepEscrow (claimId : Nat)
  deriving DecidableEq, Repr

def findEscrow (es : List LockedPreOnboardEscrow) (eid : Nat) : Option LockedPreOnboardEscrow :=
  es.find? fun e => e.escrowId == eid

def findClaim (cs : List ApprovedModeEClaim) (cid : Nat) : Option ApprovedModeEClaim :=
  cs.find? fun c => c.claimId == cid

def markEscrowSwept (es : List LockedPreOnboardEscrow) (eid : Nat) : List LockedPreOnboardEscrow :=
  es.map fun e => if e.escrowId == eid then { e with swept := true } else e

def bumpClaimRetry (cs : List ApprovedModeEClaim) (cid : Nat) : List ApprovedModeEClaim :=
  cs.map fun c => if c.claimId == cid then { c with retryAttempt := c.retryAttempt + 1 } else c

/-- Board step parameterized by `rule1ApproveAdvance`:
* `true` (`Rule 1` shipped): `nextInc gateKey` advances to `incarnation + 1` and `slotTau` enters
  `consumedSlots` **immediately at `approveModeEClaim`**, before any seat seals its `pqtr_sched` seed.
* `false` (broken post-sweep advance): `nextInc gateKey` and `consumedSlots` advance only at
  `sweepEscrow`, enabling the private-reconstruction quiet-stall attack! -/
def boardStep (rule1ApproveAdvance : Bool) (st : PreOnboardBoardState) (act : BoardAction) :
    Option PreOnboardBoardState :=
  match act with
  | .lockEscrow eid g inc tau pol val =>
    if (findEscrow st.escrows eid).isNone &&
       inc == st.nextInc g &&
       !st.consumedSlots.contains tau &&
       !(st.escrows.any fun e => e.slotTau == tau) then
      some { st with escrows := ⟨eid, g, inc, tau, pol, val, false⟩ :: st.escrows }
    else none
  | .approveModeEClaim cid eid ekR zkOk =>
    match findEscrow st.escrows eid with
    | none => none
    | some e =>
      if zkOk && !e.swept &&
         (findClaim st.approvedClaims cid).isNone &&
         !(st.approvedClaims.any fun c => c.escrowId == eid) &&
         e.incarnation < st.nextInc e.gateKey + 1 &&
         (if rule1ApproveAdvance then
            e.incarnation == st.nextInc e.gateKey && !st.consumedSlots.contains e.slotTau
          else true) then
        let claim : ApprovedModeEClaim :=
          ⟨cid, eid, e.gateKey, e.incarnation, e.slotTau, e.claimPolicyCommit, ekR, 1⟩
        if rule1ApproveAdvance then
          some { st with
            nextInc := updInc st.nextInc e.gateKey (e.incarnation + 1)
            consumedSlots := e.slotTau :: st.consumedSlots
            approvedClaims := claim :: st.approvedClaims }
        else
          some { st with approvedClaims := claim :: st.approvedClaims }
      else none
  | .retryApprovedClaim cid =>
    match findClaim st.approvedClaims cid with
    | none => none
    | some c =>
      match findEscrow st.escrows c.escrowId with
      | some e =>
        if !e.swept then
          some { st with approvedClaims := bumpClaimRetry st.approvedClaims cid }
        else none
      | none => none
  | .sweepEscrow cid =>
    match findClaim st.approvedClaims cid with
    | none => none
    | some c =>
      match findEscrow st.escrows c.escrowId with
      | some e =>
        if !e.swept then
          let nextI := if rule1ApproveAdvance then st.nextInc
                       else updInc st.nextInc e.gateKey (max (st.nextInc e.gateKey) (e.incarnation + 1))
          let nextS := if rule1ApproveAdvance then st.consumedSlots
                       else e.slotTau :: st.consumedSlots
          some { st with
            nextInc := nextI
            consumedSlots := nextS
            escrows := markEscrowSwept st.escrows c.escrowId }
        else none
      | none => none

/-- Multi-step reflexively-transitively closed runs of `boardStep`. -/
inductive BoardRuns (rule1 : Bool) : PreOnboardBoardState → PreOnboardBoardState → Prop where
  | refl (s : PreOnboardBoardState) : BoardRuns rule1 s s
  | step {s t u : PreOnboardBoardState} (act : BoardAction) :
      boardStep rule1 s act = some t → BoardRuns rule1 t u → BoardRuns rule1 s u

theorem boardStep_true_mono {s t : PreOnboardBoardState} {act : BoardAction}
    (h : boardStep true s act = some t) :
    (∀ g, s.nextInc g ≤ t.nextInc g) ∧ (∀ tau, tau ∈ s.consumedSlots → tau ∈ t.consumedSlots) := by
  cases act with
  | lockEscrow eid g inc tau pol val =>
    simp only [boardStep] at h
    split at h
    · cases h; exact ⟨fun _ => Nat.le_refl _, fun _ h => h⟩
    · cases h
  | approveModeEClaim cid eid ekR zkOk =>
    simp only [boardStep] at h
    cases he : findEscrow s.escrows eid with
    | none => rw [he] at h; cases h
    | some e =>
      rw [he] at h
      simp only [↓reduceIte] at h
      split at h
      · rename_i hcond
        cases h
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        have hinc : e.incarnation = s.nextInc e.gateKey := hcond.2.1
        refine ⟨fun g => ?_, fun tau htau => List.mem_cons_of_mem _ htau⟩
        dsimp only
        unfold updInc
        split
        · rename_i hg; subst hg; omega
        · exact Nat.le_refl _
      · cases h
  | retryApprovedClaim cid =>
    simp only [boardStep] at h
    cases hc : findClaim s.approvedClaims cid with
    | none => rw [hc] at h; cases h
    | some c =>
      rw [hc] at h
      dsimp only at h
      cases he : findEscrow s.escrows c.escrowId with
      | none => rw [he] at h; cases h
      | some e =>
        rw [he] at h
        dsimp only at h
        split at h
        · cases h; exact ⟨fun _ => Nat.le_refl _, fun _ h => h⟩
        · cases h
  | sweepEscrow cid =>
    simp only [boardStep] at h
    cases hc : findClaim s.approvedClaims cid with
    | none => rw [hc] at h; cases h
    | some c =>
      rw [hc] at h
      dsimp only at h
      cases he : findEscrow s.escrows c.escrowId with
      | none => rw [he] at h; cases h
      | some e =>
        rw [he] at h
        dsimp only at h
        split at h
        · cases h; exact ⟨fun _ => Nat.le_refl _, fun _ h => h⟩
        · cases h

theorem boardRuns_true_mono {s u : PreOnboardBoardState} (r : BoardRuns true s u) :
    (∀ g, s.nextInc g ≤ u.nextInc g) ∧ (∀ tau, tau ∈ s.consumedSlots → tau ∈ u.consumedSlots) := by
  induction r with
  | refl => exact ⟨fun _ => Nat.le_refl _, fun _ h => h⟩
  | step act hs _ ih =>
    obtain ⟨m1, m2⟩ := boardStep_true_mono hs
    exact ⟨fun g => Nat.le_trans (m1 g) (ih.1 g), fun tau ht => ih.2 tau (m2 tau ht)⟩

/-- **`rule1_approve_time_incarnation_blocks_quiet_stall` [Mechanized]:**
Under `Rule 1` (`rule1ApproveAdvance = true`), as soon as `approveModeEClaim` succeeds for an escrow
at `(e.gateKey, e.incarnation, e.slotTau)`:
1. `e.incarnation < u.nextInc e.gateKey` and `e.slotTau ∈ u.consumedSlots` hold in **every** future
   reachable state `u` (`BoardRuns true t u`) — even if the claimant reconstructs the `t` shares
   off-chain and **never** calls `sweepEscrow` (quiet stall);
2. Every subsequent attempt to lock a new escrow at `(e.gateKey, e.incarnation)` OR on `e.slotTau`
   is deterministically refused (`= none`);
3. Paid delivery retries (`retryApprovedClaim cid`, `Rule 4`) on the approved claim succeed while
   unswept without advancing `nextInc` a second time. -/
theorem rule1_approve_time_incarnation_blocks_quiet_stall
    {s t u : PreOnboardBoardState} {cid eid : Nat} {ekR : Bytes} {e : LockedPreOnboardEscrow}
    (he : findEscrow s.escrows eid = some e)
    (hApp : boardStep true s (.approveModeEClaim cid eid ekR true) = some t)
    (hRun : BoardRuns true t u) :
    e.incarnation < u.nextInc e.gateKey ∧
    e.slotTau ∈ u.consumedSlots ∧
    (∀ eid2 tau2 pol2 val2,
      boardStep true u (.lockEscrow eid2 e.gateKey e.incarnation tau2 pol2 val2) = none) ∧
    (∀ eid2 g2 inc2 pol2 val2,
      boardStep true u (.lockEscrow eid2 g2 inc2 e.slotTau pol2 val2) = none) ∧
    (∃ tRetry, boardStep true t (.retryApprovedClaim cid) = some tRetry ∧
      tRetry.nextInc = t.nextInc) := by
  simp only [boardStep, he, ↓reduceIte] at hApp
  split at hApp
  · rename_i hcond
    cases hApp
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hcond
    have hUnswept : e.swept = false := hcond.1.1.1.1.2
    obtain ⟨mInc, mSlot⟩ := boardRuns_true_mono hRun
    have hIncT : updInc s.nextInc e.gateKey (e.incarnation + 1) e.gateKey = e.incarnation + 1 := by
      simp [updInc]
    have hLt : e.incarnation < u.nextInc e.gateKey := by
      have hm := mInc e.gateKey
      dsimp only at hm
      rw [hIncT] at hm
      omega
    have hMem : e.slotTau ∈ u.consumedSlots := mSlot e.slotTau List.mem_cons_self
    refine ⟨hLt, hMem, ?_, ?_, ?_⟩
    · intro eid2 tau2 pol2 val2
      simp only [boardStep]
      split
      · rename_i hbad
        simp only [Bool.and_eq_true, beq_iff_eq] at hbad
        have : e.incarnation = u.nextInc e.gateKey := hbad.1.1.2
        omega
      · rfl
    · intro eid2 g2 inc2 pol2 val2
      simp only [boardStep]
      split
      · rename_i hbad
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hbad
        have hNot : u.consumedSlots.contains e.slotTau = false := hbad.1.2
        have hYes : u.consumedSlots.contains e.slotTau = true := List.contains_iff_mem.2 hMem
        rw [hYes] at hNot
        cases hNot
      · rfl
    · let claim0 : ApprovedModeEClaim :=
        ⟨cid, eid, e.gateKey, e.incarnation, e.slotTau, e.claimPolicyCommit, ekR, 1⟩
      refine ⟨{
        nextInc := updInc s.nextInc e.gateKey (e.incarnation + 1)
        consumedSlots := e.slotTau :: s.consumedSlots
        escrows := s.escrows
        approvedClaims := bumpClaimRetry (claim0 :: s.approvedClaims) cid }, ?_, rfl⟩
      simp only [claim0, boardStep, findClaim, List.find?_cons, beq_self_eq_true, he, hUnswept, Bool.not_false, ↓reduceIte]
  · cases hApp

def emptyBoard : PreOnboardBoardState :=
  { nextInc := fun _ => 0, consumedSlots := [], escrows := [], approvedClaims := [] }

/-- Quiet-stall trace on `boardStep rule1`:
1. Sender 1 locks escrow 10 at `(gate = 7, inc = 0, slotTau = 100)`;
2. Corrupt claimant gets `approveModeEClaim` (`claimId = 1`) at `inc = 0` (reconstructing `t` seeds
   privately off-chain) and **withholds `sweepEscrow 1`**;
3. Victim Sender 2 queries `nextInc 7` (`= 0` without `Rule 1`!) and locks escrow 20 at `(gate = 7, inc = 0, slotTau = 101)`. -/
def quietStallTrace (rule1 : Bool) : Option PreOnboardBoardState :=
  (boardStep rule1 emptyBoard (.lockEscrow 10 7 0 100 [0xAA] 50)).bind fun s1 =>
  (boardStep rule1 s1 (.approveModeEClaim 1 10 [0xE1] true)).bind fun s2 =>
    boardStep rule1 s2 (.lockEscrow 20 7 0 101 [0xAA] 500)

/-- **`#tooth tooth_post_sweep_incarnation_allows_quiet_stall` [Mechanized]:**
Without `Rule 1` (`rule1ApproveAdvance = false`), withholding `sweepEscrow` leaves incarnation `0` open
so a second deposit locks onto compromised incarnation `0` (`isSome = true`); with `Rule 1`
(`rule1ApproveAdvance = true`), the exact same quiet-stall trace is refused (`isNone = true`). -/
#tooth tooth_post_sweep_incarnation_allows_quiet_stall :
    (quietStallTrace false).isSome = true ∧
    (quietStallTrace true).isNone = true := by decide

/-! ## 3. Durable Leaf Puncture Before Share Emission (`Rule P`) -/

/-- Per-seat durable write-ahead log (`FsBeltWal` + `pqtr_sched::Master::puncture`) state.
`liveSlots` are the unpunctured GGM leaves still held in memory; `puncturedWal` is persisted to disk
before any sealed share bytes leave the seat; `emitted` logs `(slotTau, claimPolicyCommit)` pairs
that left the seat. -/
structure SilentPreOnboardSeatState where
  seatIdx : Nat
  liveSlots : List Nat
  puncturedWal : List Nat
  emitted : List (Nat × Bytes)
  deriving DecidableEq, Repr

/-- Seat share-emission transition parameterized by `rulePPuncture`:
* `true` (`Rule P` shipped): verifies `slotTau ∈ liveSlots`, `slotTau ∉ puncturedWal`, and `zkValid`,
  then **durably persists `slotTau` into `puncturedWal` and erases `slotTau` from `liveSlots`** before
  emitting the share for `(slotTau, claimPolicyCommit)`.
* `false` (unpunctured slot reuse bug): deduplicates only `(slotTau, claimPolicyCommit)` without
  puncturing `slotTau` across distinct policies! -/
def seatEmitModeEShare (rulePPuncture : Bool) (st : SilentPreOnboardSeatState)
    (slotTau : Nat) (claimPolicyCommit : Bytes) (zkValid : Bool) :
    Option SilentPreOnboardSeatState :=
  if !zkValid || !st.liveSlots.contains slotTau then
    none
  else if rulePPuncture then
    if st.puncturedWal.contains slotTau then
      none
    else
      some { st with
        liveSlots := st.liveSlots.filter (· != slotTau)
        puncturedWal := slotTau :: st.puncturedWal
        emitted := (slotTau, claimPolicyCommit) :: st.emitted }
  else
    if st.emitted.contains (slotTau, claimPolicyCommit) then
      none
    else
      some { st with emitted := (slotTau, claimPolicyCommit) :: st.emitted }

inductive SeatRuns (ruleP : Bool) : SilentPreOnboardSeatState → SilentPreOnboardSeatState → Prop where
  | refl (s : SilentPreOnboardSeatState) : SeatRuns ruleP s s
  | emit {s t u : SilentPreOnboardSeatState} (tau : Nat) (pol : Bytes) (zkOk : Bool) :
      seatEmitModeEShare ruleP s tau pol zkOk = some t →
      SeatRuns ruleP t u →
      SeatRuns ruleP s u

/-- Seat WAL invariant maintained under `Rule P`:
1. Every emitted `(tau, pol)` has `tau ∈ puncturedWal`;
2. Every `tau ∈ puncturedWal` has been erased from `liveSlots` (`tau ∉ liveSlots`);
3. `emitted` contains at most one entry per `slotTau` (`(emitted.map Prod.fst).Nodup`). -/
structure SeatWalInv (st : SilentPreOnboardSeatState) : Prop where
  emittedInWal : ∀ p ∈ st.emitted, p.1 ∈ st.puncturedWal
  walErasedFromLive : ∀ tau ∈ st.puncturedWal, tau ∉ st.liveSlots
  uniqueSlotEmission : (st.emitted.map Prod.fst).Nodup

theorem seatEmit_true_preserves_inv {s t : SilentPreOnboardSeatState} {tau : Nat} {pol : Bytes} {zkOk : Bool}
    (hInv : SeatWalInv s) (hStep : seatEmitModeEShare true s tau pol zkOk = some t) :
    SeatWalInv t := by
  unfold seatEmitModeEShare at hStep
  split at hStep
  · cases hStep
  · simp only [↓reduceIte] at hStep
    split at hStep
    · cases hStep
    · rename_i hNotInWal
      cases hStep
      have hTauNotWal : tau ∉ s.puncturedWal := fun hm =>
        hNotInWal (List.contains_iff_mem.2 hm)
      have hTauNotEmitted : tau ∉ s.emitted.map Prod.fst := by
        intro hm
        obtain ⟨p, hp, hfst⟩ := List.mem_map.1 hm
        rw [← hfst] at hTauNotWal
        exact hTauNotWal (hInv.emittedInWal p hp)
      refine ⟨?_, ?_, List.nodup_cons.2 ⟨hTauNotEmitted, hInv.uniqueSlotEmission⟩⟩
      · intro p hp
        rcases List.mem_cons.1 hp with rfl | hp
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hInv.emittedInWal p hp)
      · intro x hx hLive
        obtain ⟨hInOld, hNeq⟩ := List.mem_filter.1 hLive
        simp only [bne_iff_ne] at hNeq
        rcases List.mem_cons.1 hx with rfl | hx
        · exact hNeq rfl
        · exact hInv.walErasedFromLive x hx hInOld

theorem seatRuns_true_preserves_inv {s u : SilentPreOnboardSeatState}
    (hInv : SeatWalInv s) (hRun : SeatRuns true s u) : SeatWalInv u := by
  induction hRun with
  | refl => exact hInv
  | emit _ _ _ hs _ ih => exact ih (seatEmit_true_preserves_inv hInv hs)

theorem nodup_fst_unique_policy :
    ∀ (l : List (Nat × Bytes)) {tau : Nat} {pol₁ pol₂ : Bytes},
      (l.map Prod.fst).Nodup → (tau, pol₁) ∈ l → (tau, pol₂) ∈ l → pol₁ = pol₂
  | [], _, _, _, _, h1, _ => by cases h1
  | (t, p) :: rest, tau, pol₁, pol₂, hnd, h1, h2 => by
    obtain ⟨hNotMem, hRestNd⟩ := List.nodup_cons.1 hnd
    rcases List.mem_cons.1 h1 with hEq1 | hIn1
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq1
      rcases List.mem_cons.1 h2 with hEq2 | hIn2
      · exact (Prod.mk.inj hEq2).2.symm
      · exfalso
        exact hNotMem (List.mem_map.2 ⟨(tau, pol₂), hIn2, rfl⟩)
    · rcases List.mem_cons.1 h2 with hEq2 | hIn2
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq2
        exfalso
        exact hNotMem (List.mem_map.2 ⟨(tau, pol₁), hIn1, rfl⟩)
      · exact nodup_fst_unique_policy rest hRestNd hIn1 hIn2

/-- **`ruleP_puncture_prevents_cross_policy_slot_reuse` [Mechanized]:**
Starting from any clean seat state (`emitted = []`, `puncturedWal = []`), along **every** `Rule P`
execution (`SeatRuns true`):
1. Any slot `tau` for which a share was emitted has been durably punctured (`tau ∈ u.puncturedWal`)
   and erased from the seat's live GGM leaves (`tau ∉ u.liveSlots`);
2. No seat ever emits shares for slot `tau` under two distinct `claimPolicyCommit`s (`pol₁ = pol₂`),
   and any second `seatEmitModeEShare true u tau pol₂ true` returns `none`. -/
theorem ruleP_puncture_prevents_cross_policy_slot_reuse
    (seatIdx : Nat) (initialSlots : List Nat) {u : SilentPreOnboardSeatState}
    (hRun : SeatRuns true ⟨seatIdx, initialSlots, [], []⟩ u) :
    (∀ tau pol, (tau, pol) ∈ u.emitted →
      tau ∈ u.puncturedWal ∧ tau ∉ u.liveSlots ∧
      ∀ pol₂, seatEmitModeEShare true u tau pol₂ true = none) ∧
    (∀ tau pol₁ pol₂, (tau, pol₁) ∈ u.emitted → (tau, pol₂) ∈ u.emitted → pol₁ = pol₂) := by
  have hInit : SeatWalInv ⟨seatIdx, initialSlots, [], []⟩ :=
    ⟨(fun _ h => by cases h), (fun _ h => by cases h), List.nodup_nil⟩
  have hInv := seatRuns_true_preserves_inv hInit hRun
  refine ⟨fun tau pol hMem => ?_, fun tau pol₁ pol₂ h1 h2 =>
    nodup_fst_unique_policy u.emitted hInv.uniqueSlotEmission h1 h2⟩
  have hWal : tau ∈ u.puncturedWal := hInv.emittedInWal (tau, pol) hMem
  have hNotLive : tau ∉ u.liveSlots := hInv.walErasedFromLive tau hWal
  refine ⟨hWal, hNotLive, fun pol₂ => ?_⟩
  unfold seatEmitModeEShare
  have hLiveFalse : u.liveSlots.contains tau = false :=
    Bool.eq_false_iff.2 fun hc => hNotLive (List.contains_iff_mem.1 hc)
  rw [hLiveFalse]
  simp

/-- Cross-policy slot-reuse check across a `(t = 2, N = 3)` committee on slot `tau = 7`:
Alice's escrow binds `(tau = 7, policyAlice = [0xA1])`; Bob's escrow binds `(tau = 7, policyBob = [0xB2])`.
Because `pqtr_sched` slot keys depend on `(member, tag = tau)` alone, `t = 2` releases for `tau = 7`
obtained under `policyBob` reconstruct Alice's slot-`7` threshold key if seats emit for both! -/
def crossPolicyReuseExperiment (ruleP : Bool) : Bool :=
  let seats0 : List SilentPreOnboardSeatState :=
    [⟨0, [7, 8], [], []⟩, ⟨1, [7, 8], [], []⟩, ⟨2, [7, 8], [], []⟩]
  -- Honest claimant Alice claims `policyAlice = [0xA1]` at seats 0 and 1
  let afterAlice := seats0.filterMap fun s => seatEmitModeEShare ruleP s 7 [0xA1] true
  -- Attacker Bob claims `policyBob = [0xB2]` on the SAME slot `7` at those seats
  let bobObtainedSeeds := (afterAlice.filterMap fun s => seatEmitModeEShare ruleP s 7 [0xB2] true).length
  decide (2 ≤ bobObtainedSeeds)

/-- **`#tooth tooth_unpunctured_slot_reuse_cross_decrypts` [Mechanized]:**
Without `Rule P` (`ruleP = false`), Bob collects `2 ≥ t` valid slot-`7` `pqtr_sched` seeds under
`policyBob ≠ policyAlice` and cross-decrypts Alice's slot-`7` ciphertext (`= true`); with `Rule P`
(`ruleP = true`), durable leaf puncture refuses Bob at every seat (`= false`). -/
#tooth tooth_unpunctured_slot_reuse_cross_decrypts :
    crossPolicyReuseExperiment false = true ∧
    crossPolicyReuseExperiment true = false := by decide

/-! ## 4. `Mode E` `ek_R`-Sealed Seed Release & Deterministic NIZK-Free `dk_R` Public Blame -/

/-- Cryptographic operations interface for `Mode E` ML-KEM + SIV + seat signature + `pqtr_sched`
key-derivation verification (`FraudProof` check). -/
structure ModeECrypto where
  /-- Deterministic ML-KEM keygen `ek_R ← KeyGen(dkSeed64)`. -/
  kemEkFromSeed : Bytes → Bytes
  /-- Deterministic ML-KEM encapsulation `(kemCt, sharedKey) ← Encaps(ek_R, coins)`. -/
  kemEncaps : Bytes → Bytes → Bytes × Bytes
  /-- Deterministic ML-KEM decapsulation `sharedKey? ← Decaps(dkSeed64, kemCt)`. -/
  kemDecaps : Bytes → Bytes → Option Bytes
  /-- KEM correctness: decapsulating `Encaps(KeyGen(dkSeed), coins).1` under `dkSeed` recovers the shared key. -/
  kemCorrect : ∀ dkSeed coins,
    kemDecaps dkSeed (kemEncaps (kemEkFromSeed dkSeed) coins).1 =
      some (kemEncaps (kemEkFromSeed dkSeed) coins).2
  /-- SIV authenticated seal `sivSeal key ad plaintext = (sivTag, ctBody)`. -/
  sivSeal : Bytes → Bytes → Bytes → Bytes × Bytes
  /-- SIV authenticated open `sivOpen key ad sivTag ctBody = some plaintext`. -/
  sivOpen : Bytes → Bytes → Bytes → Bytes → Option Bytes
  /-- SIV correctness on matching `(key, ad)`. -/
  sivCorrect : ∀ key ad pt,
    sivOpen key ad (sivSeal key ad pt).1 (sivSeal key ad pt).2 = some pt
  /-- Canonical `pqtr_sched::Release` codec (`encode` / `decode`). -/
  encodeRelease : Release → Bytes
  decodeRelease : Bytes → Option Release
  releaseCodecRoundtrip : ∀ r, decodeRelease (encodeRelease r) = some r
  /-- Hash function `H` for `pqtr_sched` Merkle leaves/nodes (`keccakNum`) and key-hash derivation
  from the 64-byte leaf seed (`FraudProof` check: `kemKeyHashOfSeed rel.seed == rel.keyHash`). -/
  schedHash : Bytes → Nat
  kemKeyHashOfSeed : Bytes → Nat
  /-- Seat signature scheme `(sign, verify)`. -/
  seatSign : Bytes → Bytes → Bytes
  seatVerify : Bytes → Bytes → Bytes → Bool
  seatSignCorrect : ∀ sk pk msg, pk = kemEkFromSeed sk → seatVerify pk msg (seatSign sk msg) = true

/-- Full `pqtr_sched` release check against a seat's 56-byte `ScheduleCommit56`:
checks BOTH the Keccak Merkle opening (`GuardedWallet.releaseOk`) AND that `rel.seed` actually
generates the committed ML-KEM encapsulation key (`kemKeyHashOfSeed rel.seed == rel.keyHash`,
rejecting `FraudProof` seeds!). -/
def verifyPqtrRelease (mc : ModeECrypto) (commit : ScheduleCommit56) (tag : Tag) (rel : Release) : Bool :=
  releaseOk mc.schedHash commit.toGuardianRec tag.lane rel &&
  (mc.kemKeyHashOfSeed rel.seed == rel.keyHash)

/-- Signed `Mode E` sealed share emitted by seat `seat` to the claimant's fresh one-time `ekR`. -/
structure ModeESealedShare where
  seat : Nat
  slotTag : Tag
  claimPolicyCommit : Bytes
  ekR : Bytes
  kemCt : Bytes
  sivTag : Bytes
  encBody : Bytes
  signature : Bytes
  deriving DecidableEq

/-- Domain-separated associated data & signed transcript of a `ModeESealedShare`. -/
def ModeESealedShare.headerAd (seat : Nat) (slotTag : Tag) (pol ekR kemCt : Bytes) : Bytes :=
  digest50 "DRGPONB/MODEE-HDR/v2" [le 4 seat, slotTag.bytes, pol, ekR, kemCt]

def ModeESealedShare.signedTranscript (m : ModeESealedShare) : Bytes :=
  digest50 "DRGPONB/MODEE-SIG/v2"
    [ModeESealedShare.headerAd m.seat m.slotTag m.claimPolicyCommit m.ekR m.kemCt, m.sivTag, m.encBody]

/-- Honest seat's `Mode E` sealing function: seals `rel` under `ekR` and signs the envelope. -/
def honestModeESeal (mc : ModeECrypto) (seatSk : Bytes) (seat : Nat) (slotTag : Tag)
    (claimPolicyCommit ekR : Bytes) (rel : Release) (encapsCoins : Bytes) : ModeESealedShare :=
  let (kemCt, sharedKey) := mc.kemEncaps ekR encapsCoins
  let ad := ModeESealedShare.headerAd seat slotTag claimPolicyCommit ekR kemCt
  let (sivTag, encBody) := mc.sivSeal sharedKey ad (mc.encodeRelease rel)
  let unsigned : ModeESealedShare :=
    { seat, slotTag, claimPolicyCommit, ekR, kemCt, sivTag, encBody, signature := [] }
  { unsigned with signature := mc.seatSign seatSk unsigned.signedTranscript }

/-- Deterministic outcome of the NIZK-free `Mode E` public blame judge when a claimant publishes `dkSeed64`. -/
inductive BlameVerdict where
  /-- The seat's signed message opens to a valid `pqtr_sched` release matching its 56 B commitment. -/
  | validShare (rel : Release)
  /-- The seat signed a message for `expectedEkR` that failed KEM decapsulation, SIV auth, `Release`
  decoding, `pqtr_sched` Merkle inclusion, or `FraudProof` key-derivation consistency. -/
  | convictedSeat (culprit : Nat)
  /-- Unsigned/tampered message, wrong slot/policy, or `dkSeed64` does not generate `expectedEkR`:
  nobody is convicted. -/
  | invalidComplaint
  deriving DecidableEq

/-- Deterministic NIZK-free public blame judge (`ModeEBlameJudge::verify_blame`):
1. Checks `dkSeed64` generates the approved `expectedEkR`, and `msg` matches `(expectedSlotTag, expectedPolicy, expectedEkR)`;
2. Checks `seatAuthPk` signed `msg.signedTranscript` (preventing ciphertext-tampering framing);
3. Decapsulates `msg.kemCt` with `dkSeed64`, verifies SIV tag, decodes `Release`, and checks
   `verifyPqtrRelease` against the seat's 56-byte `ScheduleCommit56`. Any failure in step 3
   deterministically convicts `msg.seat` with zero NIZKs! -/
def modeEVerifyBlame (mc : ModeECrypto)
    (dkSeed64 expectedEkR : Bytes)
    (expectedSlotTag : Tag) (expectedPolicy : Bytes)
    (seatCommit : ScheduleCommit56) (seatAuthPk : Bytes)
    (msg : ModeESealedShare) : BlameVerdict :=
  if mc.kemEkFromSeed dkSeed64 != expectedEkR ||
     msg.ekR != expectedEkR ||
     msg.slotTag != expectedSlotTag ||
     msg.claimPolicyCommit != expectedPolicy ||
     !mc.seatVerify seatAuthPk msg.signedTranscript msg.signature then
    .invalidComplaint
  else
    match mc.kemDecaps dkSeed64 msg.kemCt with
    | none => .convictedSeat msg.seat
    | some sharedKey =>
      let ad := ModeESealedShare.headerAd msg.seat msg.slotTag msg.claimPolicyCommit msg.ekR msg.kemCt
      match mc.sivOpen sharedKey ad msg.sivTag msg.encBody with
      | none => .convictedSeat msg.seat
      | some plain =>
        match mc.decodeRelease plain with
        | none => .convictedSeat msg.seat
        | some rel =>
          if verifyPqtrRelease mc seatCommit expectedSlotTag rel then
            .validShare rel
          else
            .convictedSeat msg.seat

/-- **`modeE_opt_in_blame_honest_never_slashed_and_bad_seed_convicted` [Mechanized]:**
1. **Honest seat grief-repellence (zero framing)**:
   - Any message that fails `seatVerify seatAuthPk` (e.g. bit-flipped ciphertext) or any complaint
     with a wrong `dkSeed64'` (`kemEkFromSeed dkSeed64' ≠ msg.ekR`) returns `.invalidComplaint`;
   - Any message genuinely produced by `honestModeESeal` from a valid release (`verifyPqtrRelease = true`)
     can **never** return `.convictedSeat culprit` under *any* adversary-chosen `(dkSeed64', expectedEkR')`!
2. **Deterministic conviction completeness**:
   Whenever a seat signs a `ModeESealedShare` for `(expectedSlotTag, expectedPolicy, expectedEkR = kemEkFromSeed dkSeed64)`
   whose payload either fails KEM decapsulation, fails SIV authentication, fails `Release` decoding,
   or opens to a bogus/FraudProof `Release` (`verifyPqtrRelease = false`), publishing `dkSeed64`
   deterministically returns `.convictedSeat msg.seat`! -/
theorem modeE_opt_in_blame_honest_never_slashed_and_bad_seed_convicted
    (mc : ModeECrypto) (seatCommit : ScheduleCommit56) (seatSk seatAuthPk : Bytes) :
    -- (1a) Unsigned / tampered messages never convict anyone
    (∀ dkS ekR tag pol msg culprit,
      mc.seatVerify seatAuthPk msg.signedTranscript msg.signature = false →
      modeEVerifyBlame mc dkS ekR tag pol seatCommit seatAuthPk msg ≠ .convictedSeat culprit) ∧
    -- (1b) Honest sealed shares never convict the honest seat under ANY submitted (dkSeed64', expectedEkR')
    (∀ seat tag pol ekR rel coins dkS' ekR' tag' pol' culprit,
      verifyPqtrRelease mc seatCommit tag rel = true →
      modeEVerifyBlame mc dkS' ekR' tag' pol' seatCommit seatAuthPk
        (honestModeESeal mc seatSk seat tag pol ekR rel coins) ≠ .convictedSeat culprit) ∧
    -- (2) Any seat-signed share for `ekR = kemEkFromSeed dkSeed64` carrying a malformed body or bad/FraudProof seed is convicted
    (∀ dkSeed64 tag pol msg,
      mc.seatVerify seatAuthPk msg.signedTranscript msg.signature = true →
      msg.ekR = mc.kemEkFromSeed dkSeed64 →
      msg.slotTag = tag →
      msg.claimPolicyCommit = pol →
      (∀ rel,
        (mc.kemDecaps dkSeed64 msg.kemCt).bind (fun k =>
          (mc.sivOpen k (ModeESealedShare.headerAd msg.seat msg.slotTag msg.claimPolicyCommit msg.ekR msg.kemCt)
            msg.sivTag msg.encBody).bind mc.decodeRelease) = some rel →
        verifyPqtrRelease mc seatCommit tag rel = false) →
      modeEVerifyBlame mc dkSeed64 (mc.kemEkFromSeed dkSeed64) tag pol seatCommit seatAuthPk msg =
        .convictedSeat msg.seat) := by
  refine ⟨?_, ?_, ?_⟩
  · intro dkS ekR tag pol msg culprit hBadSig
    unfold modeEVerifyBlame
    rw [hBadSig]
    simp
  · intro seat tag pol ekR rel coins dkS' ekR' tag' pol' culprit hValidRel
    let msg := honestModeESeal mc seatSk seat tag pol ekR rel coins
    show modeEVerifyBlame mc dkS' ekR' tag' pol' seatCommit seatAuthPk msg ≠ .convictedSeat culprit
    unfold modeEVerifyBlame
    split
    · simp
    · rename_i hGuard
      simp only [Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne] at hGuard
      have hDk : mc.kemEkFromSeed dkS' = ekR' :=
        Classical.byContradiction fun h => hGuard (.inl (.inl (.inl (.inl h))))
      have hMsgEk : msg.ekR = ekR' :=
        Classical.byContradiction fun h => hGuard (.inl (.inl (.inl (.inr h))))
      have hMsgTag : msg.slotTag = tag' :=
        Classical.byContradiction fun h => hGuard (.inl (.inl (.inr h)))
      have hEkEq : ekR = mc.kemEkFromSeed dkS' := by
        have : msg.ekR = ekR := rfl
        rw [← this, hMsgEk, hDk]
      have hTagEq : tag = tag' := hMsgTag
      subst hTagEq
      have hDec : mc.kemDecaps dkS' msg.kemCt = some (mc.kemEncaps ekR coins).2 := by
        show mc.kemDecaps dkS' (mc.kemEncaps ekR coins).1 = some (mc.kemEncaps ekR coins).2
        rw [hEkEq]
        exact mc.kemCorrect dkS' coins
      rw [hDec]
      dsimp only
      have hAd : ModeESealedShare.headerAd msg.seat msg.slotTag msg.claimPolicyCommit msg.ekR msg.kemCt =
          ModeESealedShare.headerAd seat msg.slotTag pol ekR (mc.kemEncaps ekR coins).1 := rfl
      rw [hAd]
      have hSiv : mc.sivOpen (mc.kemEncaps ekR coins).2
          (ModeESealedShare.headerAd seat msg.slotTag pol ekR (mc.kemEncaps ekR coins).1)
          msg.sivTag msg.encBody = some (mc.encodeRelease rel) := by
        exact mc.sivCorrect _ _ _
      rw [hSiv]
      dsimp only
      rw [mc.releaseCodecRoundtrip rel]
      dsimp only
      rw [hValidRel]
      simp
  · intro dkSeed64 tag pol msg hSig hEk hTag hPol hBad
    unfold modeEVerifyBlame
    have hGuardFalse :
        (mc.kemEkFromSeed dkSeed64 != mc.kemEkFromSeed dkSeed64 ||
         msg.ekR != mc.kemEkFromSeed dkSeed64 ||
         msg.slotTag != tag ||
         msg.claimPolicyCommit != pol ||
         !mc.seatVerify seatAuthPk msg.signedTranscript msg.signature) = false := by
      simp [hEk, hTag, hPol, hSig]
    rw [hGuardFalse]
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hDec : mc.kemDecaps dkSeed64 msg.kemCt with
    | none => rfl
    | some k =>
      dsimp only
      cases hSiv : mc.sivOpen k
          (ModeESealedShare.headerAd msg.seat msg.slotTag msg.claimPolicyCommit msg.ekR msg.kemCt)
          msg.sivTag msg.encBody with
      | none => rfl
      | some plain =>
        dsimp only
        cases hRel : mc.decodeRelease plain with
        | none => rfl
        | some rel =>
          dsimp only
          have hBind :
              (mc.kemDecaps dkSeed64 msg.kemCt).bind (fun k =>
                (mc.sivOpen k (ModeESealedShare.headerAd msg.seat msg.slotTag msg.claimPolicyCommit msg.ekR msg.kemCt)
                  msg.sivTag msg.encBody).bind mc.decodeRelease) = some rel := by
            simp [hDec, hSiv, hRel]
          rw [hBad rel hBind]
          rfl

/-! ## 5. Atomic `DRGPOOL5` Sweep & Self-Custody `ObliviousDirectory` Graduation -/

/-- Shielded `DRGPOOL5` note created upon claiming a pre-onboarding escrow. -/
structure ShieldedPool5Note where
  noteCommitment : Bytes
  value : Nat
  ownerPrincipalPin : Bytes
  deriving DecidableEq, Repr

/-- Graduated living directory entry in `ObliviousDirectoryAccount` pinning the claimant's own
post-quantum `Authmesh` / `wallet-authority` root (`principalPin`). -/
structure GraduatedDirectoryEntry where
  nameKey : Bytes
  recordSeq : Nat
  principalPin : Bytes
  origin : WebOrigin
  selfCustodied : Bool
  deriving DecidableEq, Repr

/-- Coupled pre-onboarding + `DRGPOOL5` + `ObliviousDirectory` state for atomic graduation. -/
structure PreOnboardGraduationLedger where
  threshold : Nat
  seats : List ScheduleCommit56
  escrows : List LockedPreOnboardEscrow
  spentEscrowNullifiers : List Bytes
  pool5Notes : List ShieldedPool5Note
  directory : List GraduatedDirectoryEntry

def unsweptEscrowSum : List LockedPreOnboardEscrow → Nat
  | [] => 0
  | e :: es => (if e.swept then 0 else e.value) + unsweptEscrowSum es

def pool5NoteSum : List ShieldedPool5Note → Nat
  | [] => 0
  | n :: ns => n.value + pool5NoteSum ns

/-- Domain-separated one-time escrow sweep nullifier (`DRGPONB/SWEEPNF/v2`). -/
def escrowSweepNullifier (escrowId slotTau : Nat) (claimPolicyCommit : Bytes) : Bytes :=
  digest50 "DRGPONB/SWEEPNF/v2" [le 8 escrowId, le 8 slotTau, claimPolicyCommit]

/-- Count of distinct committee seats in `seats` with a valid `pqtr_sched` release for `slotTag`. -/
def countValidSeatReleases (mc : ModeECrypto) (seats : List ScheduleCommit56) (slotTag : Tag)
    (rels : List (Nat × Release)) : Nat :=
  ((List.range seats.length).filter fun idx =>
    match seats[idx]? with
    | some c => rels.any fun r => r.1 == idx && verifyPqtrRelease mc c slotTag r.2
    | none => false).length

/-- Atomic claim + graduation transition:
1. Verifies `threshold ≤ countValidSeatReleases` opening the `(t, N)` slot-`τ` claim secret;
2. Verifies ZK policy + `PqTlsnFact` statement (`zkGradProofOk`) binding `(origin, handleHash, senderSalt)`
   to `e.claimPolicyCommit`, `nameKey`, and the claimant's self-custodied `claimantPrincipalPin`;
3. Checks the escrow is unswept, its nullifier `nf` is unspent, and `nameKey` is not yet registered;
4. Atomically marks the escrow swept, records `nf`, mints a `DRGPOOL5` note of exact value `e.value`
   to `claimantPrincipalPin`, and registers `GraduatedDirectoryEntry` at `recordSeq = 1`! -/
def atomicClaimAndGraduate (mc : ModeECrypto) (st : PreOnboardGraduationLedger)
    (escrowId : Nat) (slotTag : Tag) (rels : List (Nat × Release))
    (origin : WebOrigin) (nameLen : Nat) (canonHandle64 senderSalt32 : Bytes)
    (ekRDigest32 nameKey claimantPrincipalPin freshNoteCm : Bytes)
    (zkTlsnFactOk : Bool) : Option PreOnboardGraduationLedger :=
  match findEscrow st.escrows escrowId with
  | none => none
  | some e =>
    let nf := claimNullifier32 e.slotTau e.claimPolicyCommit ekRDigest32
    let sweepNf := escrowSweepNullifier e.escrowId e.slotTau e.claimPolicyCommit
    if !e.swept &&
       zkTlsnFactOk &&
       slotTag.lane == e.slotTau &&
       claimPolicyCommit50 origin.code nameLen canonHandle64 senderSalt32 == e.claimPolicyCommit &&
       decide (1 ≤ st.threshold) &&
       decide (st.threshold ≤ countValidSeatReleases mc st.seats slotTag rels) &&
       !st.spentEscrowNullifiers.contains nf &&
       !st.spentEscrowNullifiers.contains sweepNf &&
       !(st.directory.any fun d => d.nameKey == nameKey) then
      some { st with
        escrows := markEscrowSwept st.escrows escrowId
        spentEscrowNullifiers := nf :: sweepNf :: st.spentEscrowNullifiers
        pool5Notes := ⟨freshNoteCm, e.value, claimantPrincipalPin⟩ :: st.pool5Notes
        directory := ⟨nameKey, 1, claimantPrincipalPin, origin, true⟩ :: st.directory }
    else none

/-- Subsequent directory update after graduation: checked **solely** against the self-custodied
`principalPin` (`Authmesh` / `wallet-authority`) with zero committee seats! -/
def updateGraduatedDirectoryEntry (dir : List GraduatedDirectoryEntry)
    (nameKey newPrincipalPin : Bytes) (expectedSeq : Nat)
    (signedByCurrentPin : Bytes → Bool) : Option (List GraduatedDirectoryEntry) :=
  match dir.find? (fun d => d.nameKey == nameKey) with
  | none => none
  | some d =>
    if d.recordSeq == expectedSeq && signedByCurrentPin d.principalPin then
      some (dir.map fun x =>
        if x.nameKey == nameKey then
          { x with recordSeq := d.recordSeq + 1, principalPin := newPrincipalPin }
        else x)
    else none

theorem unsweptEscrowSum_markSwept :
    ∀ (es : List LockedPreOnboardEscrow) (eid : Nat) (e : LockedPreOnboardEscrow),
      (es.map (·.escrowId)).Nodup →
      findEscrow es eid = some e →
      e.swept = false →
      unsweptEscrowSum (markEscrowSwept es eid) + e.value = unsweptEscrowSum es
  | [], _, _, _, hFind, _ => by simp [findEscrow] at hFind
  | x :: xs, eid, e, hNd, hFind, hUnswept => by
    obtain ⟨hNotIn, hRestNd⟩ := List.nodup_cons.1 hNd
    simp only [findEscrow, List.find?_cons] at hFind
    by_cases hEq : x.escrowId == eid
    · simp only [hEq, Option.some.injEq] at hFind
      subst e
      have hRestUnchanged : markEscrowSwept xs eid = xs := by
        refine Eq.trans (b := xs.map id) (List.map_congr_left ?_) (List.map_id _)
        intro y hy
        have hne : y.escrowId ≠ eid := by
          intro heq
          apply hNotIn
          exact List.mem_map.mpr ⟨y, hy, heq.trans (eq_of_beq hEq).symm⟩
        simp [hne]
      change unsweptEscrowSum ((_ :: markEscrowSwept xs eid)) + x.value = _
      rw [hRestUnchanged]
      simp [unsweptEscrowSum, hEq, hUnswept, Nat.add_comm]
    · simp only [hEq] at hFind
      have ih := unsweptEscrowSum_markSwept xs eid e hRestNd hFind hUnswept
      simp only [markEscrowSwept, List.map_cons, unsweptEscrowSum, hEq, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc] at ih ⊢
      rw [ih]

/-- **`graduation_conserves_value_and_pins_self_custody` [Mechanized]:**
Whenever `atomicClaimAndGraduate` succeeds on an escrow `e` (with distinct `escrowId`s):
1. **Exact value conservation**: `unsweptEscrowSum st'.escrows + pool5NoteSum st'.pool5Notes =
   unsweptEscrowSum st.escrows + pool5NoteSum st.pool5Notes`, and the claimant receives a fresh
   `DRGPOOL5` note of exact value `e.value` owned by `claimantPrincipalPin`;
2. **Self-custody directory pin**: `st'.directory` binds `nameKey` at `recordSeq = 1` to
   `claimantPrincipalPin` (`selfCustodied = true`), and subsequent `updateGraduatedDirectoryEntry`
   succeeds iff authorized by `claimantPrincipalPin` (independent of all committee seats);
3. **Replay / double-sweep refusal**: any second `atomicClaimAndGraduate` for `escrowId` returns `none`. -/
theorem graduation_conserves_value_and_pins_self_custody
    (mc : ModeECrypto) {st st' : PreOnboardGraduationLedger}
    {escrowId : Nat} {slotTag : Tag} {rels : List (Nat × Release)}
    {origin : WebOrigin} {nameLen : Nat} {canon64 ss ekDig nameKey claimantPin noteCm : Bytes} {zkOk : Bool}
    {e : LockedPreOnboardEscrow}
    (hNd : (st.escrows.map (·.escrowId)).Nodup)
    (hFind : findEscrow st.escrows escrowId = some e)
    (hStep : atomicClaimAndGraduate mc st escrowId slotTag rels origin nameLen canon64 ss ekDig nameKey claimantPin noteCm zkOk = some st') :
    unsweptEscrowSum st'.escrows + pool5NoteSum st'.pool5Notes =
      unsweptEscrowSum st.escrows + pool5NoteSum st.pool5Notes ∧
    ⟨noteCm, e.value, claimantPin⟩ ∈ st'.pool5Notes ∧
    st'.directory.find? (fun d => d.nameKey == nameKey) =
      some ⟨nameKey, 1, claimantPin, origin, true⟩ ∧
    (∀ nextPin,
      (updateGraduatedDirectoryEntry st'.directory nameKey nextPin 1 (fun pin => pin == claimantPin)).isSome = true ∧
      (∀ wrongAuth : Bytes → Bool, wrongAuth claimantPin = false →
        updateGraduatedDirectoryEntry st'.directory nameKey nextPin 1 wrongAuth = none)) ∧
    (∀ tag2 rels2 o2 len2 h64_2 ss2 ek2 nk2 pin2 cm2 zk2,
      atomicClaimAndGraduate mc st' escrowId tag2 rels2 o2 len2 h64_2 ss2 ek2 nk2 pin2 cm2 zk2 = none) := by
  unfold atomicClaimAndGraduate at hStep
  rw [hFind] at hStep
  dsimp only at hStep
  split at hStep
  · rename_i hCond
    cases hStep
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hCond
    have hUnswept : e.swept = false := hCond.1.1.1.1.1.1.1.1
    have hSum := unsweptEscrowSum_markSwept st.escrows escrowId e hNd hFind hUnswept
    refine ⟨?_, List.mem_cons_self, ?_, ?_, ?_⟩
    · simp only [pool5NoteSum]
      omega
    · simp
    · intro nextPin
      refine ⟨?_, fun wrongAuth hWrong => ?_⟩
      · simp [updateGraduatedDirectoryEntry]
      · simp [updateGraduatedDirectoryEntry, hWrong]
    · intro tag2 rels2 o2 len2 h64_2 ss2 ek2 nk2 pin2 cm2 zk2
      unfold atomicClaimAndGraduate
      cases hF2 : findEscrow (markEscrowSwept st.escrows escrowId) escrowId with
      | none => rfl
      | some e2 =>
        have hSwept2 : e2.swept = true := by
          have hMem := List.mem_of_find?_eq_some hF2
          have hKey := List.find?_some hF2
          obtain ⟨x, _, hx⟩ := List.mem_map.mp hMem
          subst e2
          by_cases h : x.escrowId == escrowId
          · simp [h]
          · simp [h] at hKey
        simp [hSwept2]
  · cases hStep

#assert_std_axioms
  ScheduleCommit56.encode_length
  ScheduleCommit56.encode_inj
  squeezeByteList_length
  turboShake256List_length
  frame_inj
  WebOrigin.encode_inj
  claimPolicyPreimage_one_block
  claimPolicyPreimage_inj
  claimPolicyCommit50_length
  claimNullifier32_length
  finXor_invol_left
  silent_preonboard_zero_send_leak_pRHL
  boardStep_true_mono
  boardRuns_true_mono
  rule1_approve_time_incarnation_blocks_quiet_stall
  tooth_post_sweep_incarnation_allows_quiet_stall
  seatEmit_true_preserves_inv
  seatRuns_true_preserves_inv
  nodup_fst_unique_policy
  ruleP_puncture_prevents_cross_policy_slot_reuse
  tooth_unpunctured_slot_reuse_cross_decrypts
  modeE_opt_in_blame_honest_never_slashed_and_bad_seed_convicted
  unsweptEscrowSum_markSwept
  graduation_conserves_value_and_pins_self_custody

end PanZk.Bushel.SilentPreOnboarding
