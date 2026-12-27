-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Tooth
import Dsig.Tactics.StdAxioms
import Dsig.Tactics.KernelDecide
import Dsig.Prelude.ProbabilisticRelationalHoare
import Dsig.Emit.TurboShake
import PanZk.Bushel.PqSmartWallet
import PanZk.Bushel.GuardedWallet
import PanZk.Zkvm.SolanaSquaredPayWord

/-!
# Silent `pqtr-sched` Pre-Onboarding (`Mode E`) and Atomic Self-Custody Graduation

This file models the board and release transitions. The ledger authenticates
its state and the notary verifier. The cache abstracts an atomic durable checkpoint.
The concrete send reduces transcript privacy to policy privacy. For a fresh
random-oracle response the two complete publication traces couple exactly.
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

/-- Load the five wire fields without truncating any of them. -/
def ScheduleCommit56.ofWire (member : Fin (256 ^ 4)) (chain epoch : Fin (256 ^ 8))
    (count : Fin (256 ^ 4)) (root : Fin (256 ^ 32)) : ScheduleCommit56 :=
  ⟨member.val, chain.val, epoch.val, count.val, root.val⟩

theorem ScheduleCommit56.ofWire_fits (member : Fin (256 ^ 4)) (chain epoch : Fin (256 ^ 8))
    (count : Fin (256 ^ 4)) (root : Fin (256 ^ 32)) :
    (ScheduleCommit56.ofWire member chain epoch count root).Fits :=
  ⟨member.isLt, chain.isLt, epoch.isLt, count.isLt, root.isLt⟩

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

def hash32 (label : String) (msg : Bytes) : Bytes :=
  Dsig.Emit.turboShake256List (label.toUTF8.data.toList ++ msg) 0x1f 32

def originHostDigest (origin : WebOrigin) := hash32 "DRGPONB/ORIGIN/v2" origin.encode

def tagDigest32 (tag : Tag) (gate incarnation : Nat) (ctDaDigest noteCm : Bytes) :=
  hash32 "DRGPONB/TAG/v2" (tag.bytes ++ le 32 gate ++ le 8 incarnation ++ ctDaDigest ++ noteCm)

theorem tag_wire_length (tag : Tag) : tag.bytes.length = 41 := by
  simp only [Tag.bytes, List.length_append, le_length]
  rfl

def claimPolicyPreimage (origin : WebOrigin) (nameLen : Nat) (canonHandle64 senderSalt32 : Bytes) : Bytes :=
  claimPolicyTagBytes ++ originHostDigest origin ++ le 8 nameLen ++ canonHandle64 ++ senderSalt32

theorem claimPolicyPreimage_length {origin : WebOrigin} {nameLen : Nat} {canonHandle64 senderSalt32 : Bytes}
    (hh : canonHandle64.length = 64) (hs : senderSalt32.length = 32) :
    (claimPolicyPreimage origin nameLen canonHandle64 senderSalt32).length = 153 := by
  have hTag : claimPolicyTagBytes.length = 17 := by decide
  simp [claimPolicyPreimage, originHostDigest, hash32, turboShake256List_length, hTag, le_length, hh, hs]

/-- Framing recovers the full digest. Recovering a host from it would additionally
require binding of the hash. -/
theorem claimPolicyPreimage_inj {o₁ o₂ : WebOrigin} {l₁ l₂ : Nat} {h₁ h₂ s₁ s₂ : Bytes}
    (hl₁ : l₁ < 256 ^ 8) (hl₂ : l₂ < 256 ^ 8)
    (hh₁ : h₁.length = 64) (hh₂ : h₂.length = 64)
    (hs₁ : s₁.length = 32) (hs₂ : s₂.length = 32)
    (heq : claimPolicyPreimage o₁ l₁ h₁ s₁ = claimPolicyPreimage o₂ l₂ h₂ s₂) :
    originHostDigest o₁ = originHostDigest o₂ ∧ l₁ = l₂ ∧ h₁ = h₂ ∧ s₁ = s₂ := by
  simp only [claimPolicyPreimage] at heq
  obtain ⟨heq123, eqS⟩ := List.append_inj' heq (by rw [hs₁, hs₂])
  obtain ⟨heq12, eqH⟩ := List.append_inj' heq123 (by rw [hh₁, hh₂])
  obtain ⟨heq1, eqL⟩ := List.append_inj' heq12 (by rw [le_length, le_length])
  obtain ⟨-, eqO⟩ := List.append_inj heq1 rfl
  exact ⟨eqO, le_inj _ _ _ hl₁ hl₂ eqL, eqH, eqS⟩

def claimPolicyCommit50 (origin : WebOrigin) (nameLen : Nat) (canonHandle64 senderSalt32 : Bytes) : Bytes :=
  Dsig.Emit.turboShake256List (claimPolicyPreimage origin nameLen canonHandle64 senderSalt32) 0x1f 50

theorem claimPolicyCommit50_length (origin : WebOrigin) (nameLen : Nat) (canonHandle64 senderSalt32 : Bytes) :
    (claimPolicyCommit50 origin nameLen canonHandle64 senderSalt32).length = 50 :=
  turboShake256List_length _ _ 50

def claimNullifier32 (tagDigest policyCommit50 : Bytes) : Bytes :=
  Dsig.Emit.turboShake256List (claimNfTagBytes ++ tagDigest ++ policyCommit50) 0x1f 32

theorem claimNullifier32_length (tagDigest policyCommit50 : Bytes) :
    (claimNullifier32 tagDigest policyCommit50).length = 32 :=
  turboShake256List_length _ _ 32

def claimFact32 (origin : WebOrigin) (len : Nat) (handle salt nf pin ekDigest : Bytes) :=
  let dest := hash32 "DRGPONB/DEST/v2" (nf ++ pin ++ ekDigest)
  hash32 "DRGPONB/FACT/v2" (originHostDigest origin ++ le 8 len ++ handle ++ salt ++ dest)

/-- The public fields of `SilentPreOnboardAnchor`. -/
structure PreOnboardOnChainAnchor where
  slotTau : Tag
  claimPolicyCommit : Bytes
  ctDaDigest : Bytes
  noteCm : Bytes
  value : Nat
  deriving DecidableEq

/-- Observe both publications and any interactive requests. The ciphertext
lives in DA, so a comparison of the anchor alone would miss an observation. -/
inductive SendEvent where
  | requestSignature (seat : Nat)
  | publishDA (ciphertext : Bytes)
  | post (anchor : PreOnboardOnChainAnchor)
  deriving DecidableEq

def sendCommitteeSignaturesRequired (trace : List SendEvent) : Nat :=
  trace.countP fun event => match event with
    | .requestSignature _ => true
    | _ => false

/-- The fixed schedule and its public encryption algorithm. The coin draw
supplies the note seed and encryption randomness independently of the target. -/
structure SendSchedule (n : Nat) where
  slot : Tag
  value : Nat
  seed : Fin n → Bytes
  encrypt : Tag → Bytes → Bytes → Fin n → Bytes

/-- `SilentPreOnboardEscrow::seal_note_seed`, including both domain-separated
digests. A single policy commitment selects the encryption context and is
absorbed into the pool note commitment. -/
def sealNoteSeed {n : Nat} (s : SendSchedule n) (policy : Bytes) : Dist n (List SendEvent) :=
  fun i =>
    let seed := s.seed i
    let ct := s.encrypt s.slot policy seed i
    [.publishDA ct, .post ⟨s.slot, policy, hash32 "DRGPONB/CT-DA/v2" ct,
      hash32 "DRGPONB/POOL5-NOTE-CM/v2" (seed ++ policy ++ le 8 s.value), s.value⟩]

structure SendTarget where
  origin : WebOrigin
  nameLen : Nat
  canonHandle64 : Bytes

def SendTarget.policy (t : SendTarget) : Dist (2 ^ 256) Bytes :=
  fun salt => claimPolicyCommit50 t.origin t.nameLen t.canonHandle64 (le 32 salt.val)

/-- Concrete send with 32 bytes of salt. -/
def sendNoteSeed {n : Nat} (s : SendSchedule n) (t : SendTarget) :=
  t.policy.bind (sealNoteSeed s)

/-- Once the policy bytes agree, both publications can use identical seed
and encryption coins. This applies to either policy experiment. -/
theorem sealNoteSeed_bound {m n ε : Nat} {x y : Dist m Bytes} (s : SendSchedule n)
    (h : PrhlTriple m x y Eq ε) :
    PrhlTriple (m * n) (x.bind (sealNoteSeed s)) (y.bind (sealNoteSeed s)) Eq (ε * n) := by
  have hseal : ∀ x y, x = y →
      PrhlTriple n (sealNoteSeed s x) (sealNoteSeed s y) Eq 0 := by
    rintro x _ rfl
    exact prhl_bijection_zero_loss n _ _ Eq id (fun _ _ e => e) (fun _ => rfl)
  simpa only [Nat.mul_zero, Nat.add_zero] using
    (prhl_bind (f₁ := sealNoteSeed s) (f₂ := sealNoteSeed s) h hseal)

/-- Privacy reduction for the concrete TurboSHAKE send. The whole transcript
costs at most the salt-to-policy distinguishing bound. The extra factor `n`
just changes the denominator from salt draws to joint draws. -/
theorem sendNoteSeed_policy_bound {n ε : Nat} (s : SendSchedule n) (a b : SendTarget)
    (h : PrhlTriple (2 ^ 256) a.policy b.policy Eq ε) :
    PrhlTriple (2 ^ 256 * n) (sendNoteSeed s a) (sendNoteSeed s b) Eq (ε * n) :=
  sealNoteSeed_bound s h

/-- The fresh, single-query random oracle experiment. We index a uniform
400-bit reply by its XOR offset from the concrete policy digest. This is an
ideal oracle coin in addition to the 256-bit salt. -/
def finXor (w : Nat) (a b : Fin (2 ^ w)) : Fin (2 ^ w) :=
  ⟨a.val ^^^ b.val, Nat.xor_lt_two_pow a.isLt b.isLt⟩

theorem finXor_invol_left (w : Nat) (a b : Fin (2 ^ w)) :
    finXor w a (finXor w a b) = b := by
  apply Fin.ext
  dsimp [finXor]
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

def policyNat : Bytes → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * policyNat bs

theorem policyNat_roundtrip (bs : Bytes) :
    policyNat bs < 256 ^ bs.length ∧ le bs.length (policyNat bs) = bs := by
  induction bs with
  | nil => exact ⟨by decide, rfl⟩
  | cons b bs ih =>
    have hb : b.toNat < 256 := b.toNat_lt
    simp only [List.length_cons, policyNat, Nat.pow_succ, le]
    have hmod : (b.toNat + 256 * policyNat bs) % 256 = b.toNat := by omega
    have hdiv : (b.toNat + 256 * policyNat bs) / 256 = policyNat bs := by omega
    refine ⟨by omega, ?_⟩
    rw [hmod, hdiv, ih.2]
    simp

section FreshOracle

set_option exponentiation.threshold 400

def policyWord (t : SendTarget) (salt : Fin (2 ^ 256)) : Fin (2 ^ 400) :=
  ⟨policyNat (t.policy salt), by
    have h := (policyNat_roundtrip (t.policy salt)).1
    have hlen : (t.policy salt).length = 50 := claimPolicyCommit50_length _ _ _ _
    rw [hlen] at h
    exact h⟩

def freshPolicy (t : SendTarget) (salt : Fin (2 ^ 256)) : Dist (2 ^ 400) Bytes :=
  fun mask => le 50 (finXor 400 (policyWord t salt) mask).val

theorem freshPolicy_zero (t : SendTarget) (salt : Fin (2 ^ 256)) :
    freshPolicy t salt 0 = t.policy salt := by
  have h := (policyNat_roundtrip (t.policy salt)).2
  have hlen : (t.policy salt).length = 50 := claimPolicyCommit50_length _ _ _ _
  rw [hlen] at h
  simpa only [freshPolicy, finXor, policyWord, Fin.val_zero, Nat.xor_zero] using h

/-- One fresh policy query, followed by exactly the concrete publication code. -/
def sendAfterOracle {n : Nat} (s : SendSchedule n)
    (oracle : Fin (2 ^ 256) → Dist (2 ^ 400) Bytes) :=
  ((show Dist (2 ^ 256) (Fin (2 ^ 256)) from id).bind oracle).bind (sealNoteSeed s)

def freshSend {n : Nat} (s : SendSchedule n) (t : SendTarget) :=
  sendAfterOracle s (freshPolicy t)

/-- Independent reference experiment with exactly fifty uniform bytes. -/
def uniformPolicy (_ : Fin (2 ^ 256)) : Dist (2 ^ 400) Bytes :=
  fun i => le 50 i.val

theorem freshPolicy_uniform (t : SendTarget) (salt : Fin (2 ^ 256)) :
    PrhlTriple (2 ^ 400) (freshPolicy t salt) (uniformPolicy salt) Eq 0 := by
  let shift := finXor 400 (policyWord t salt)
  refine prhl_bijection_zero_loss _ _ _ Eq shift ?_ (fun _ => rfl)
  intro x y h
  simpa only [shift, finXor_invol_left] using congrArg shift h

theorem freshPolicy_eq {a b : SendTarget} (salt : Fin (2 ^ 256)) :
    PrhlTriple (2 ^ 400) (freshPolicy a salt) (freshPolicy b salt) Eq 0 := by
  let shift := fun (t : SendTarget) => finXor 400 (policyWord t salt)
  have hinj : ∀ t, Function.Injective (shift t) := by
    intro t x y h
    have heq := congrArg (shift t) h
    simpa only [shift, finXor_invol_left] using heq
  refine prhl_bijection_zero_loss _ _ _ Eq (fun u => shift b (shift a u))
    (fun _ _ h => hinj a (hinj b h)) ?_
  intro i
  simp only [freshPolicy, shift, finXor_invol_left]

theorem sendAfterOracle_eq {n : Nat} (s : SendSchedule n)
    (f g : Fin (2 ^ 256) → Dist (2 ^ 400) Bytes)
    (h : ∀ salt, PrhlTriple (2 ^ 400) (f salt) (g salt) Eq 0) :
    PrhlTriple (2 ^ 256 * 2 ^ 400 * n) (sendAfterOracle s f) (sendAfterOracle s g) Eq 0 := by
  have hseed : PrhlTriple (2 ^ 256) (show Dist (2 ^ 256) (Fin (2 ^ 256)) from id)
      (show Dist (2 ^ 256) (Fin (2 ^ 256)) from id) Eq 0 :=
    prhl_bijection_zero_loss _ _ _ Eq id (fun _ _ e => e) (fun _ => rfl)
  have hpol := prhl_bind (f₁ := f) (f₂ := g) (R₂ := Eq)
    (eps₂ := 0) hseed (by rintro x _ rfl; exact h x)
  simpa only [Nat.mul_zero, Nat.zero_mul, Nat.add_zero, sendAfterOracle] using
    sealNoteSeed_bound s hpol

/-- For the concrete salted policy digest, the full publication trace and
every Boolean distinguisher inherit its coupling error. The factor `n + 1`
accounts for the independent note and encryption draws. For a fresh
random-oracle reply the same publication step gives zero loss against a
uniform reply and between targets. -/
theorem silent_preonboard_zero_send_leak_pRHL {n : Nat} (s : SendSchedule (n + 1)) (a b : SendTarget) :
    (∀ ε, PrhlTriple (2 ^ 256) a.policy b.policy Eq ε →
      PrhlTriple (2 ^ 256 * (n + 1)) (sendNoteSeed s a) (sendNoteSeed s b) Eq (ε * (n + 1)) ∧
      ∀ D, natAbsDiff ((sendNoteSeed s a).mass D) ((sendNoteSeed s b).mass D) ≤ ε * (n + 1)) ∧
    (∀ t salt i, (SendTarget.policy t salt).length = 50 ∧
      sendNoteSeed s t (finProdJoin salt i) =
        sealNoteSeed s (claimPolicyCommit50 t.origin t.nameLen t.canonHandle64 (le 32 salt.val)) i ∧
      sendCommitteeSignaturesRequired (sendNoteSeed s t (finProdJoin salt i)) = 0 ∧
      sealNoteSeed s (freshPolicy t salt 0) i = sendNoteSeed s t (finProdJoin salt i)) ∧
    PrhlTriple (2 ^ 256 * 2 ^ 400 * (n + 1))
      (freshSend s a) (sendAfterOracle s uniformPolicy) Eq 0 ∧
    PrhlTriple (2 ^ 256 * 2 ^ 400 * (n + 1)) (freshSend s a) (freshSend s b) Eq 0 ∧
    ∀ D, natAbsDiff ((freshSend s a).mass D) ((freshSend s b).mass D) = 0 := by
  have hz := sendAfterOracle_eq s (freshPolicy a) (freshPolicy b) freshPolicy_eq
  refine ⟨?_, ?_, sendAfterOracle_eq s (freshPolicy a) uniformPolicy (freshPolicy_uniform a),
    hz, fun D => Nat.eq_zero_of_le_zero
    (prhl_triple_distinguisher_bound hz D D (fun _ _ h => congrArg D h))⟩
  · intro ε h
    have hc := sendNoteSeed_policy_bound s a b h
    exact ⟨hc, fun D => prhl_triple_distinguisher_bound hc D D (fun _ _ e => congrArg D e)⟩
  intro t salt i
  rw [sendNoteSeed, Dist.bind_apply_join, freshPolicy_zero]
  exact ⟨claimPolicyCommit50_length _ _ _ _, rfl, rfl, rfl⟩

theorem no_coupling_of_distinct_handles {m : Nat} (hm : 0 < m)
    (x y : Dist m (List SendEvent)) (a b : Bytes) (hne : a ≠ b) :
    ¬ PrhlTriple m (x.map (fun trace => (a, trace))) (y.map (fun trace => (b, trace))) Eq 0 := by
  rintro ⟨_, _, bad, _, _, hrel, hcount⟩
  have hall : bad = fun _ => true := by
    funext i
    cases h : bad i with
    | true => rfl
    | false => exact False.elim (hne (congrArg Prod.fst (hrel i h)))
  simp only [hall, countBadFin, countBad, ↓reduceIte, qsum_const, Nat.mul_one] at hcount
  exact Nat.not_le_of_lt hm hcount

/-- Appending the clear handle to DA breaks exact coupling even with an
ideal policy oracle. Every joint draw would have to be marked bad. -/
#tooth tooth_clear_handle_breaks_send_privacy :
    ∀ (n : Nat) (s : SendSchedule (n + 1)) (a b : SendTarget),
      a.canonHandle64 ≠ b.canonHandle64 →
      ¬ PrhlTriple (2 ^ 256 * 2 ^ 400 * (n + 1))
        ((freshSend s a).map (fun trace => (a.canonHandle64, trace)))
        ((freshSend s b).map (fun trace => (b.canonHandle64, trace))) Eq 0 := by
  intro n s a b hne
  exact no_coupling_of_distinct_handles
    (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))) (Nat.succ_pos n))
    (freshSend s a) (freshSend s b) a.canonHandle64 b.canonHandle64 hne

end FreshOracle

#tooth tooth_interactive_send_requires_signature :
    sendCommitteeSignaturesRequired [.requestSignature 7, .publishDA [1]] = 1 := by decide

/-! ## 2. Approve-Time Incarnation Advance (`Rule 1`) vs. Post-Sweep Quiet-Stall Attack -/

/-- All fields belong to the lock, including the sender's refund address
and the first ledger slot at which only a refund is possible for a pending lock. -/
structure LockedPreOnboardEscrow where
  escrowId : Nat
  gateKey : Nat
  incarnation : Nat
  slotTau : Tag
  claimPolicyCommit : Bytes
  ctDaDigest : Bytes
  noteCm : Bytes
  value : Nat
  sender : Nat
  expiresAt : Option Nat
  swept : Bool
  deriving DecidableEq

def LockedPreOnboardEscrow.expired (e : LockedPreOnboardEscrow) (now : Nat) : Bool :=
  e.expiresAt.any fun deadline => decide (deadline ≤ now)

def LockedPreOnboardEscrow.nullifier (e : LockedPreOnboardEscrow) : Bytes :=
  claimNullifier32 (tagDigest32 e.slotTau e.gateKey e.incarnation e.ctDaDigest e.noteCm)
    e.claimPolicyCommit

structure ApprovedModeEClaim where
  claimId : Nat
  escrow : LockedPreOnboardEscrow
  ekR : Bytes
  retryAttempt : Nat
  deriving DecidableEq

/-- The ledger supplies the clock and the proof and notary verifier. -/
structure PreOnboardBoardState where
  nextInc : Nat × Tag → Nat
  consumedSlots : List Tag
  escrows : List LockedPreOnboardEscrow
  approvedClaims : List ApprovedModeEClaim
  refunds : List (Nat × Nat)
  now : Nat
  accepts : LockedPreOnboardEscrow → Bytes → Bool

def updInc (f : Nat × Tag → Nat) (g : Nat × Tag) (v : Nat) :=
  fun x => if x = g then v else f x

inductive BoardAction where
  | lockEscrow (e : LockedPreOnboardEscrow)
  | approveModeEClaim (claimId escrowId : Nat) (ekR : Bytes)
  | retryApprovedClaim (claimId : Nat)
  | sweepEscrow (claimId : Nat)
  | advanceClock (slot : Nat)
  | refundExpired (escrowId : Nat)

def findEscrow (es : List LockedPreOnboardEscrow) (eid : Nat) : Option LockedPreOnboardEscrow :=
  es.find? fun e => e.escrowId == eid

def findClaim (cs : List ApprovedModeEClaim) (cid : Nat) : Option ApprovedModeEClaim :=
  cs.find? fun c => c.claimId == cid

def markEscrowSwept (es : List LockedPreOnboardEscrow) (eid : Nat) : List LockedPreOnboardEscrow :=
  es.map fun e => if e.escrowId == eid then { e with swept := true } else e

def bumpClaimRetry (cs : List ApprovedModeEClaim) (cid : Nat) : List ApprovedModeEClaim :=
  cs.map fun c => if c.claimId == cid then { c with retryAttempt := c.retryAttempt + 1 } else c

def reserve (st : PreOnboardBoardState) (e : LockedPreOnboardEscrow) : PreOnboardBoardState :=
  { st with
    nextInc := updInc st.nextInc (e.gateKey, e.slotTau) (st.nextInc (e.gateKey, e.slotTau) + 1)
    consumedSlots := e.slotTau :: st.consumedSlots }

/-- Only the approved slot advances. Approval permanently excludes refund, even if
delivery is delayed beyond expiry. A refund closes the lock and credits its original sender. -/
def boardStep (rule1 : Bool) (st : PreOnboardBoardState) (act : BoardAction) :
    Option PreOnboardBoardState :=
  match act with
  | .lockEscrow e =>
    if !e.swept && !e.expired st.now &&
       (findEscrow st.escrows e.escrowId).isNone &&
       e.incarnation == st.nextInc (e.gateKey, e.slotTau) &&
       !st.consumedSlots.contains e.slotTau &&
       !(st.escrows.any fun old => old.slotTau == e.slotTau) then
      some { st with escrows := e :: st.escrows }
    else none
  | .approveModeEClaim cid eid ekR =>
    match findEscrow st.escrows eid with
    | none => none
    | some e =>
      if !e.swept && !e.expired st.now && st.accepts e ekR &&
         (findClaim st.approvedClaims cid).isNone &&
         !(st.approvedClaims.any fun c => c.escrow.escrowId == eid) &&
         e.incarnation == st.nextInc (e.gateKey, e.slotTau) &&
         !st.consumedSlots.contains e.slotTau then
        some { (if rule1 then reserve st e else st) with
          approvedClaims := ⟨cid, e, ekR, 1⟩ :: st.approvedClaims }
      else none
  | .retryApprovedClaim cid =>
    match findClaim st.approvedClaims cid with
    | none => none
    | some c =>
      if findEscrow st.escrows c.escrow.escrowId = some c.escrow ∧ c.escrow.swept = false then
        some { st with approvedClaims := bumpClaimRetry st.approvedClaims cid }
      else none
  | .sweepEscrow cid =>
    match findClaim st.approvedClaims cid with
    | none => none
    | some c =>
      if findEscrow st.escrows c.escrow.escrowId = some c.escrow ∧ c.escrow.swept = false then
        some { (if rule1 then st else reserve st c.escrow) with
          escrows := markEscrowSwept st.escrows c.escrow.escrowId }
      else none
  | .advanceClock n => if st.now ≤ n then some { st with now := n } else none
  | .refundExpired eid =>
    match findEscrow st.escrows eid with
    | none => none
    | some e =>
      if !e.swept && e.expired st.now &&
         !(st.approvedClaims.any fun c => c.escrow.escrowId == eid) &&
         !st.consumedSlots.contains e.slotTau then
        some { (reserve st e) with
          escrows := markEscrowSwept st.escrows eid
          refunds := (e.sender, e.value) :: st.refunds }
      else none

inductive BoardRuns (rule1 : Bool) : PreOnboardBoardState → PreOnboardBoardState → Prop where
  | refl (s : PreOnboardBoardState) : BoardRuns rule1 s s
  | step {s t u : PreOnboardBoardState} (act : BoardAction) :
      boardStep rule1 s act = some t → BoardRuns rule1 t u → BoardRuns rule1 s u

theorem boardStep_true_mono {s t : PreOnboardBoardState} {act : BoardAction}
    (h : boardStep true s act = some t) :
    (∀ g, s.nextInc g ≤ t.nextInc g) ∧ (∀ tau, tau ∈ s.consumedSlots → tau ∈ t.consumedSlots) := by
  cases act <;> simp only [boardStep, ↓reduceIte] at h <;>
    repeat' first | split at h | cases h
  all_goals first
    | exact ⟨fun _ => Nat.le_refl _, fun _ hm => hm⟩
    | refine ⟨fun g => ?_, fun _ hm => List.mem_cons_of_mem _ hm⟩
      simp only [reserve, updInc]
      split <;> simp_all

theorem boardRuns_true_mono {s u : PreOnboardBoardState} (r : BoardRuns true s u) :
    (∀ g, s.nextInc g ≤ u.nextInc g) ∧ (∀ tau, tau ∈ s.consumedSlots → tau ∈ u.consumedSlots) := by
  induction r with
  | refl => exact ⟨fun _ => Nat.le_refl _, fun _ h => h⟩
  | step act hs _ ih =>
    obtain ⟨m1, m2⟩ := boardStep_true_mono hs
    exact ⟨fun g => Nat.le_trans (m1 g) (ih.1 g), fun tau ht => ih.2 tau (m2 tau ht)⟩

/-- A delivery retry changes the attempt count of the matching approval only. -/
theorem findClaim_bump {cs : List ApprovedModeEClaim} {cid : Nat}
    {c : ApprovedModeEClaim} (h : findClaim cs cid = some c) (other : Nat) :
    findClaim (bumpClaimRetry cs other) cid =
      some (if cid = other then { c with retryAttempt := c.retryAttempt + 1 } else c) := by
  induction cs with
  | nil => cases h
  | cons x xs ih =>
    by_cases hx : x.claimId = cid
    · have he : x = c := by simpa [findClaim, hx] using h
      subst c
      by_cases ho : cid = other <;> simp [findClaim, bumpClaimRetry, hx, ho]
    · have ht : findClaim xs cid = some c := by simpa [findClaim, hx] using h
      by_cases ho : x.claimId = other
      · have hne : other ≠ cid := ho ▸ hx
        simpa [findClaim, bumpClaimRetry, ho, hne] using ih ht
      · simpa [findClaim, bumpClaimRetry, ho, hx] using ih ht

/-- Approval identifiers remain pinned to the original lock and recipient.
Only the delivery counter can advance. -/
theorem boardRuns_preserve_approval {s u : PreOnboardBoardState}
    {cid k : Nat} {e : LockedPreOnboardEscrow} {ek : Bytes}
    (r : BoardRuns true s u) (hc : findClaim s.approvedClaims cid = some ⟨cid, e, ek, k⟩) :
    ∃ j, k ≤ j ∧ findClaim u.approvedClaims cid = some ⟨cid, e, ek, j⟩ := by
  induction r generalizing k with
  | refl => exact ⟨_, Nat.le_refl _, hc⟩
  | @step s t u act hs _ ih =>
    suffices ∃ i, k ≤ i ∧ findClaim t.approvedClaims cid = some ⟨cid, e, ek, i⟩ by
      obtain ⟨i, hi, hci⟩ := this
      obtain ⟨j, hj, hcj⟩ := ih hci
      exact ⟨j, Nat.le_trans hi hj, hcj⟩
    cases act <;> simp only [boardStep, ↓reduceIte] at hs <;>
      repeat' first | split at hs | cases hs
    all_goals try exact ⟨k, Nat.le_refl _, hc⟩
    · rename_i newId _ _ _ _ _ h _
      have fresh : (findClaim s.approvedClaims newId).isNone = true := by
        simp only [Bool.and_eq_true] at h
        exact h.1.1.1.2
      have hne : newId ≠ cid := by
        intro heq
        rw [heq, hc] at fresh
        cases fresh
      exact ⟨k, Nat.le_refl _, by simpa [findClaim, hne] using hc⟩
    · rename_i other _ _ _ _ _
      have hb := findClaim_bump hc other
      by_cases h : cid = other
      · exact ⟨k+1, Nat.le_succ k, by simpa only [h, ↓reduceIte] using hb⟩
      · exact ⟨k, Nat.le_refl _, by simpa only [h, ↓reduceIte] using hb⟩

/-- A withheld sweep cannot reopen this tag. Every sibling counter, its consumption
status and the pending escrows are unchanged at approval. The approved claim
persists throughout the run. If its lock is still unswept at the end, retry
increments its delivery count without consuming another slot or incarnation. -/
theorem rule1_approve_time_incarnation_blocks_quiet_stall
    {s t u : PreOnboardBoardState} {cid eid : Nat} {ekR : Bytes} {e : LockedPreOnboardEscrow}
    (he : findEscrow s.escrows eid = some e)
    (hApp : boardStep true s (.approveModeEClaim cid eid ekR) = some t)
    (hRun : BoardRuns true t u) :
    e.incarnation < u.nextInc (e.gateKey, e.slotTau) ∧
    e.slotTau ∈ u.consumedSlots ∧
    (∀ other : LockedPreOnboardEscrow, other.slotTau = e.slotTau →
      boardStep true u (.lockEscrow other) = none) ∧
    (∀ g tau, tau ≠ e.slotTau →
      t.nextInc (g, tau) = s.nextInc (g, tau) ∧
      (tau ∈ t.consumedSlots ↔ tau ∈ s.consumedSlots)) ∧
    t.escrows = s.escrows ∧
    (∃ tRetry, boardStep true t (.retryApprovedClaim cid) = some tRetry ∧
      tRetry.nextInc = t.nextInc) ∧
    ∃ k, 1 ≤ k ∧ findClaim u.approvedClaims cid = some ⟨cid, e, ekR, k⟩ ∧
      (findEscrow u.escrows eid = some e →
       ∃ v, boardStep true u (.retryApprovedClaim cid) = some v ∧
         v.nextInc = u.nextInc ∧ v.consumedSlots = u.consumedSlots ∧
         findClaim v.approvedClaims cid = some ⟨cid, e, ekR, k+1⟩) := by
  simp only [boardStep, he, ↓reduceIte] at hApp
  split at hApp
  · rename_i hcond
    cases hApp
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hcond
    have hUnswept : e.swept = false := hcond.1.1.1.1.1.1
    have hInc := hcond.1.2
    obtain ⟨mInc, mSlot⟩ := boardRuns_true_mono hRun
    have hMem : e.slotTau ∈ u.consumedSlots := mSlot e.slotTau List.mem_cons_self
    have hid : e.escrowId = eid := by
      unfold findEscrow at he
      simpa using List.find?_some he
    refine ⟨?_, hMem, ?_, ?_, rfl, ?_, ?_⟩
    · have hm := mInc (e.gateKey, e.slotTau)
      simp only [reserve, updInc, ↓reduceIte] at hm
      omega
    · intro other eq
      simp [boardStep, eq, hMem]
    · intro g tau hne
      simp [reserve, updInc, hne]
    · simp [boardStep, findClaim, reserve, hid, he, hUnswept]
    · obtain ⟨k, hk, hc⟩ := boardRuns_preserve_approval
        (cid := cid) (e := e) (ek := ekR) (k := 1) hRun (by simp [findClaim])
      refine ⟨k, hk, hc, fun hu => ?_⟩
      refine ⟨{ u with approvedClaims := bumpClaimRetry u.approvedClaims cid },
        by simp [boardStep, hc, hid, hu, hUnswept], rfl, rfl, ?_⟩
      simpa only [↓reduceIte] using findClaim_bump hc cid
  · cases hApp

theorem refund_expired_once_to_sender {s t : PreOnboardBoardState} {eid : Nat}
    {e : LockedPreOnboardEscrow} (he : findEscrow s.escrows eid = some e)
    (hr : boardStep true s (.refundExpired eid) = some t) :
    e.expired s.now = true ∧ e.swept = false ∧ e.slotTau ∉ s.consumedSlots ∧
    t.refunds = (e.sender, e.value) :: s.refunds ∧
    boardStep true t (.refundExpired eid) = none := by
  simp only [boardStep, he] at hr
  split at hr
  · rename_i h
    cases hr
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    refine ⟨h.1.1.2, h.1.1.1, fun hm => Bool.false_ne_true (h.2.symm.trans
      (List.contains_iff_mem.2 hm)), rfl, ?_⟩
    simp only [boardStep]
    split
    · rfl
    · rename_i e' hf
      have hm := List.mem_of_find?_eq_some hf
      have hk := List.find?_some hf
      obtain ⟨x, _, hx⟩ := List.mem_map.mp hm
      subst e'
      by_cases eq : x.escrowId == eid
      · simp [eq]
      · simp [eq] at hk
  · cases hr

/-- Example fixture only. Real transitions receive the ledger verifier. -/
def emptyBoard : PreOnboardBoardState :=
  ⟨fun _ => 0, [], [], [], [], 0, fun _ _ => true⟩

def exampleLock (id lane : Nat) : LockedPreOnboardEscrow :=
  ⟨id, 7, 0, ⟨0, 42, 7, lane, 0⟩, [0xaa], [0xbb], [0xcc], 50, 23, some 10, false⟩

def quietStallTrace (rule1 : Bool) : Bool :=
  let e := exampleLock 10 100
  let after := (boardStep rule1 emptyBoard (.lockEscrow e)).bind fun s =>
    boardStep rule1 s (.approveModeEClaim 1 10 [0xe1])
  after.any fun s => s.nextInc (e.gateKey, e.slotTau) == 0

#tooth tooth_post_sweep_incarnation_allows_quiet_stall :
    quietStallTrace false = true ∧ quietStallTrace true = false := by decide

def refundTrace : Option PreOnboardBoardState := do
  let s ← boardStep true emptyBoard (.lockEscrow (exampleLock 10 100))
  let s ← boardStep true s (.advanceClock 10)
  boardStep true s (.refundExpired 10)

theorem refund_goes_to_sender_at_expiry :
    refundTrace.map (·.refunds) = some [(23, 50)] := by decide

def siblingTrace : Option PreOnboardBoardState := do
  let s ← boardStep true emptyBoard (.lockEscrow (exampleLock 10 100))
  let s ← boardStep true s (.lockEscrow (exampleLock 20 101))
  let s ← boardStep true s (.approveModeEClaim 1 10 [0xe1])
  boardStep true s (.approveModeEClaim 2 20 [0xe2])

theorem sibling_locks_both_claimable : siblingTrace.isSome = true := by decide

/-- A sibling approval, clock advance past expiry and previous retry all
precede the final retry. Only sweeping the approved lock closes delivery. -/
private def lateRetry (sweep : Bool) : Option Nat := do
  let s ← siblingTrace
  let s ← boardStep true s (.advanceClock 11)
  let s ← boardStep true s (.retryApprovedClaim 1)
  let s ← if sweep then boardStep true s (.sweepEscrow 1) else some s
  let s ← boardStep true s (.retryApprovedClaim 1)
  return (← findClaim s.approvedClaims 1).retryAttempt

#tooth tooth_late_retry_until_swept :
    lateRetry false = some 3 ∧ lateRetry true = none := by decide

/-! ## 3. Durable leaf puncture and idempotent delivery

The authenticated ledger is the verifier's input. A certificate must agree with
both lookups. Retry counts are delivery metadata and never select a different key.
A checkpoint models an atomic durable write of both the puncture and sealed packet.
-/

structure ApprovedClaimCertificate where
  claimId : Nat
  escrow : LockedPreOnboardEscrow
  ekR : Bytes
  deriving DecidableEq

def ApprovedClaimCertificate.valid (c : ApprovedClaimCertificate) (b : PreOnboardBoardState) : Bool :=
  let e := c.escrow
  b.escrows.find? (fun x => x.slotTau == e.slotTau) == some e &&
    !e.swept && b.consumedSlots.contains e.slotTau &&
    b.accepts e c.ekR &&
    (findClaim b.approvedClaims c.claimId).any fun a => a.escrow == e && a.ekR == c.ekR

structure SilentPreOnboardSeatState where
  live : Tag → Bool
  wal : Tag → Option (ApprovedClaimCertificate × Bytes)

/-- No key derivation occurs on the cache path. The candidate sealed packet
is computed only on a cache miss, before the single durable state change. -/
def seatEmitModeEShare (st : SilentPreOnboardSeatState) (b : PreOnboardBoardState)
    (c : ApprovedClaimCertificate) (makePacket : ApprovedClaimCertificate → Bytes) :
    Option (SilentPreOnboardSeatState × Bytes) :=
  let tag := c.escrow.slotTau
  if c.valid b then
    match st.wal tag with
    | some (old, packet) => if old = c then some (st, packet) else none
    | none =>
      if st.live tag then
        let packet := makePacket c
        some (⟨fun t => if t = tag then false else st.live t,
               fun t => if t = tag then some (c, packet) else st.wal t⟩, packet)
      else none
  else none

theorem seat_requires_approved_lock {s t : SilentPreOnboardSeatState} {b : PreOnboardBoardState}
    {c : ApprovedClaimCertificate} {makePacket : ApprovedClaimCertificate → Bytes} {p : Bytes}
    (hs : seatEmitModeEShare s b c makePacket = some (t, p)) :
    b.escrows.find? (fun x => x.slotTau == c.escrow.slotTau) = some c.escrow ∧
    b.accepts c.escrow c.ekR = true ∧
    ∃ a, findClaim b.approvedClaims c.claimId = some a ∧ a.escrow = c.escrow ∧ a.ekR = c.ekR := by
  have hv : c.valid b = true := by
    cases h : c.valid b with
    | true => rfl
    | false => simp [seatEmitModeEShare, h] at hs
  simp only [ApprovedClaimCertificate.valid, Bool.and_eq_true, beq_iff_eq] at hv
  refine ⟨hv.1.1.1.1, hv.1.2, ?_⟩
  cases he : findClaim b.approvedClaims c.claimId with
  | none => simp [he] at hv
  | some a =>
    refine ⟨a, rfl, ?_⟩
    simpa [he] using hv.2

def SeatWalInv (s : SilentPreOnboardSeatState) : Prop :=
  ∀ tag c p, s.wal tag = some (c, p) → s.live tag = false

/-- A newly provisioned seat has its configured live slots and no saved packets. -/
def initialSeat (configured : Tag → Bool) : SilentPreOnboardSeatState :=
  ⟨configured, fun _ => none⟩

theorem initialSeat_wal (configured : Tag → Bool) : SeatWalInv (initialSeat configured) := by
  intro tag c p h
  cases h

theorem seatEmit_true_preserves_inv {s t : SilentPreOnboardSeatState} {b : PreOnboardBoardState}
    {c : ApprovedClaimCertificate} {makePacket : ApprovedClaimCertificate → Bytes} {p : Bytes}
    (hi : SeatWalInv s) (hs : seatEmitModeEShare s b c makePacket = some (t, p)) :
    SeatWalInv t ∧ t.wal c.escrow.slotTau = some (c, p) ∧
      ∀ tag, s.wal tag ≠ none → t.wal tag = s.wal tag := by
  simp only [seatEmitModeEShare] at hs
  split at hs
  · split at hs
    · rename_i old packet hw
      split at hs
      · rename_i eq
        subst old
        cases hs
        exact ⟨hi, hw, fun _ _ => rfl⟩
      · cases hs
    · rename_i hw
      split at hs
      · cases hs
        refine ⟨?_, by simp, ?_⟩
        · intro tag d q h
          by_cases eq : tag = c.escrow.slotTau
          · simp [eq]
          · exact (by simpa [eq] using hi tag d q (by simpa [eq] using h))
        · intro tag hn
          have hne : tag ≠ c.escrow.slotTau := fun eq => hn (eq ▸ hw)
          simp [hne]
      · cases hs
  · cases hs

/-- A committed packet remains deliverable byte-for-byte with any later retry
counter. No competing approval, including another key for this policy, can use it. -/
theorem ruleP_puncture_prevents_cross_policy_slot_reuse
    {s : SilentPreOnboardSeatState} {c : ApprovedClaimCertificate} {p : Bytes}
    (hi : SeatWalInv s) (hw : s.wal c.escrow.slotTau = some (c, p))
    (b : PreOnboardBoardState) (makePacket : ApprovedClaimCertificate → Bytes) :
    s.live c.escrow.slotTau = false ∧
    (c.valid b = true → seatEmitModeEShare s b c makePacket = some (s, p)) ∧
    ∀ d : ApprovedClaimCertificate, d.escrow.slotTau = c.escrow.slotTau → d ≠ c →
      seatEmitModeEShare s b d makePacket = none := by
  refine ⟨hi _ _ _ hw, fun hv => by simp [seatEmitModeEShare, hv, hw], ?_⟩
  intro d he hd
  simp [seatEmitModeEShare, he, hw, Ne.symm hd]

inductive SeatRuns : SilentPreOnboardSeatState → SilentPreOnboardSeatState → Prop where
  | refl (s : SilentPreOnboardSeatState) : SeatRuns s s
  | emit {s t u : SilentPreOnboardSeatState} {b : PreOnboardBoardState}
      {c : ApprovedClaimCertificate} {f : ApprovedClaimCertificate → Bytes} {pkt : Bytes} :
      seatEmitModeEShare s b c f = some (t, pkt) → SeatRuns t u → SeatRuns s u

/-- The first durable packet survives all later seat operations, including approvals
at sibling slots. This also rules out switching recipients across board snapshots. -/
theorem seatRuns_true_preserves_inv {s u : SilentPreOnboardSeatState}
    (hi : SeatWalInv s) (hr : SeatRuns s u) :
    SeatWalInv u ∧ ∀ tag, s.wal tag ≠ none → u.wal tag = s.wal tag := by
  induction hr with
  | refl => exact ⟨hi, fun _ _ => rfl⟩
  | emit hs _ ih =>
    obtain ⟨ht, _, hkeep⟩ := seatEmit_true_preserves_inv hi hs
    obtain ⟨hu, hrest⟩ := ih ht
    refine ⟨hu, fun tag hn => ?_⟩
    exact (hrest tag (by rw [hkeep tag hn]; exact hn)).trans (hkeep tag hn)

theorem seatRuns_from_initial {configured : Tag → Bool} {u : SilentPreOnboardSeatState}
    (r : SeatRuns (initialSeat configured) u) : SeatWalInv u :=
  (seatRuns_true_preserves_inv (initialSeat_wal configured) r).1

theorem cached_reply_after_any_run {s t u : SilentPreOnboardSeatState}
    {b : PreOnboardBoardState} {c : ApprovedClaimCertificate}
    {f : ApprovedClaimCertificate → Bytes} {pkt : Bytes}
    (hi : SeatWalInv s) (hs : seatEmitModeEShare s b c f = some (t, pkt))
    (hr : SeatRuns t u) (b' : PreOnboardBoardState) (f' : ApprovedClaimCertificate → Bytes) :
    (c.valid b' = true → seatEmitModeEShare u b' c f' = some (u, pkt)) ∧
    ∀ d : ApprovedClaimCertificate, d.escrow.slotTau = c.escrow.slotTau → d ≠ c →
      seatEmitModeEShare u b' d f' = none := by
  obtain ⟨ht, hw, _⟩ := seatEmit_true_preserves_inv hi hs
  obtain ⟨hu, hkeep⟩ := seatRuns_true_preserves_inv ht hr
  have hw' := (hkeep c.escrow.slotTau (by simp [hw])).trans hw
  exact (ruleP_puncture_prevents_cross_policy_slot_reuse hu hw' b' f').2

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

/-! A checkpoint regression with two individually approved snapshots. Each seat
returns a slot-specific fixture share to its approved recipient. The fixture
models the recipient-visible bytes after delivery. A successful result needs
both distinct seats and an authenticated round trip of the original payload. -/

private def checkpointClaim (policy recipient : Bytes) : ApprovedClaimCertificate :=
  ⟨1, { exampleLock 10 100 with claimPolicyCommit := policy }, recipient⟩

private def checkpointApproval (c : ApprovedClaimCertificate) : Option PreOnboardBoardState := do
  let s ← boardStep true emptyBoard (.lockEscrow c.escrow)
  boardStep true s (.approveModeEClaim c.claimId c.escrow.escrowId c.ekR)

private def originalClaim := checkpointClaim [0xa1] [0xe1]
private def otherClaim := checkpointClaim [0xb2] [0xe2]

private def fixtureShare (seat : UInt8) (c : ApprovedClaimCertificate) : Bytes :=
  seat :: c.escrow.slotTau.bytes

private def checkpointDelivery (persist : Bool) (seat : UInt8) : Option (Bytes × Bytes) := do
  let first ← checkpointApproval originalClaim
  let second ← checkpointApproval otherClaim
  let initial := initialSeat (fun _ => true)
  let (saved, p) ← seatEmitModeEShare initial first originalClaim (fixtureShare seat)
  let (_, q) ← seatEmitModeEShare (if persist then saved else initial)
    second otherClaim (fixtureShare seat)
  return (p, q)

/-- The test combines two fixed-length fixture shares. The original pair seals
the payload. Only bytes from the second delivery are supplied to the opener. -/
def crossPolicyReuseExperiment (persist : Bool) (mc : ModeECrypto) (payload : Bytes) :
    Option Bytes := do
  let (a₀, b₀) ← checkpointDelivery persist 0
  let (a₁, b₁) ← checkpointDelivery persist 1
  let ad := originalClaim.escrow.claimPolicyCommit
  let sealed := mc.sivSeal (a₀ ++ a₁) ad payload
  mc.sivOpen (b₀ ++ b₁) ad sealed.1 sealed.2

/-- The only mutation drops the durable checkpoint. The seat transition
and both board approvals are the same on both sides. -/
#tooth tooth_unpunctured_slot_reuse_cross_decrypts :
    originalClaim.escrow.claimPolicyCommit ≠ otherClaim.escrow.claimPolicyCommit ∧
    originalClaim.ekR ≠ otherClaim.ekR ∧
    originalClaim.escrow.slotTau = otherClaim.escrow.slotTau ∧
    ∀ (mc : ModeECrypto) (payload : Bytes),
      crossPolicyReuseExperiment false mc payload = some payload ∧
      crossPolicyReuseExperiment true mc payload = none := by
  refine ⟨by decide, by decide, rfl, ?_⟩
  intro mc payload
  have h₀ : checkpointDelivery false 0 =
      some (fixtureShare 0 originalClaim, fixtureShare 0 originalClaim) := by decide
  have h₁ : checkpointDelivery false 1 =
      some (fixtureShare 1 originalClaim, fixtureShare 1 originalClaim) := by decide
  have h : checkpointDelivery true 0 = none := by decide
  constructor
  · simp only [crossPolicyReuseExperiment, h₀, h₁, Option.bind_eq_bind, Option.bind_some]
    exact mc.sivCorrect _ _ _
  · simp [crossPolicyReuseExperiment, h]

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
  commitment56 : Bytes
  seatPkDigest : Bytes
  claimNullifier : Bytes
  kemCt : Bytes
  sivTag : Bytes
  encBody : Bytes
  signature : Bytes
  deriving DecidableEq

/-- Domain-separated associated data & signed transcript of a `ModeESealedShare`. -/
def ModeESealedShare.headerAd (seat : Nat) (slotTag : Tag) (pol nf ekR kemCt commitment56 pkDigest : Bytes) : Bytes :=
  hash32 "DRGPONB/MODEE-HDR/v2" (le 4 seat ++ slotTag.bytes ++ pol ++ nf ++ ekR ++ kemCt ++ commitment56 ++ pkDigest)

def ModeESealedShare.signedTranscript (m : ModeESealedShare) : Bytes :=
  hash32 "DRGPONB/MODEE-SIG/v2"
    (ModeESealedShare.headerAd m.seat m.slotTag m.claimPolicyCommit m.claimNullifier m.ekR m.kemCt
      m.commitment56 m.seatPkDigest ++ le 8 m.encBody.length ++ m.sivTag ++ m.encBody)

/-- Honest seat's `Mode E` sealing function: seals `rel` under `ekR` and signs the envelope. -/
def honestModeESeal (mc : ModeECrypto) (seatSk : Bytes) (seat : Nat) (slotTag : Tag)
    (claimPolicyCommit claimNullifier ekR commitment56 seatPkDigest : Bytes) (rel : Release) (encapsCoins : Bytes) : ModeESealedShare :=
  let (kemCt, sharedKey) := mc.kemEncaps ekR encapsCoins
  let ad := ModeESealedShare.headerAd seat slotTag claimPolicyCommit claimNullifier ekR kemCt commitment56 seatPkDigest
  let (sivTag, encBody) := mc.sivSeal sharedKey ad (mc.encodeRelease rel)
  let unsigned : ModeESealedShare :=
    { seat, slotTag, claimPolicyCommit, claimNullifier, commitment56, seatPkDigest, ekR, kemCt, sivTag, encBody, signature := [] }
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
     (msg.claimPolicyCommit != expectedPolicy ||
     msg.seat != seatCommit.member || msg.commitment56 != seatCommit.encode ||
     msg.seatPkDigest != hash32 "DRGPONB/SEAT-PK/v2" seatAuthPk) ||
     !mc.seatVerify seatAuthPk msg.signedTranscript msg.signature then
    .invalidComplaint
  else
    match mc.kemDecaps dkSeed64 msg.kemCt with
    | none => .convictedSeat msg.seat
    | some sharedKey =>
      let ad := ModeESealedShare.headerAd msg.seat msg.slotTag msg.claimPolicyCommit msg.claimNullifier msg.ekR msg.kemCt msg.commitment56 msg.seatPkDigest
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
    (∀ seat tag pol nf ekR comm pk rel coins dkS' ekR' tag' pol' culprit,
      verifyPqtrRelease mc seatCommit tag rel = true →
      modeEVerifyBlame mc dkS' ekR' tag' pol' seatCommit seatAuthPk
        (honestModeESeal mc seatSk seat tag pol nf ekR comm pk rel coins) ≠ .convictedSeat culprit) ∧
    -- (2) Any seat-signed share for `ekR = kemEkFromSeed dkSeed64` carrying a malformed body or bad/FraudProof seed is convicted
    (∀ dkSeed64 tag pol msg,
      mc.seatVerify seatAuthPk msg.signedTranscript msg.signature = true →
      msg.ekR = mc.kemEkFromSeed dkSeed64 →
      msg.slotTag = tag →
      msg.claimPolicyCommit = pol →
      msg.seat = seatCommit.member →
      msg.commitment56 = seatCommit.encode →
      msg.seatPkDigest = hash32 "DRGPONB/SEAT-PK/v2" seatAuthPk →
      (∀ rel,
        (mc.kemDecaps dkSeed64 msg.kemCt).bind (fun k =>
          (mc.sivOpen k (ModeESealedShare.headerAd msg.seat msg.slotTag msg.claimPolicyCommit msg.claimNullifier msg.ekR msg.kemCt msg.commitment56 msg.seatPkDigest)
            msg.sivTag msg.encBody).bind mc.decodeRelease) = some rel →
        verifyPqtrRelease mc seatCommit tag rel = false) →
      modeEVerifyBlame mc dkSeed64 (mc.kemEkFromSeed dkSeed64) tag pol seatCommit seatAuthPk msg =
        .convictedSeat msg.seat) := by
  refine ⟨?_, ?_, ?_⟩
  · intro dkS ekR tag pol msg culprit hBadSig
    unfold modeEVerifyBlame
    rw [hBadSig]
    simp
  · intro seat tag pol nf ekR comm pk rel coins dkS' ekR' tag' pol' culprit hValidRel
    let msg := honestModeESeal mc seatSk seat tag pol nf ekR comm pk rel coins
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
      have hAd : ModeESealedShare.headerAd msg.seat msg.slotTag msg.claimPolicyCommit msg.claimNullifier msg.ekR msg.kemCt msg.commitment56 msg.seatPkDigest =
          ModeESealedShare.headerAd seat msg.slotTag pol nf ekR (mc.kemEncaps ekR coins).1 comm pk := rfl
      rw [hAd]
      have hSiv : mc.sivOpen (mc.kemEncaps ekR coins).2
          (ModeESealedShare.headerAd seat msg.slotTag pol nf ekR (mc.kemEncaps ekR coins).1 comm pk)
          msg.sivTag msg.encBody = some (mc.encodeRelease rel) := by
        exact mc.sivCorrect _ _ _
      rw [hSiv]
      dsimp only
      rw [mc.releaseCodecRoundtrip rel]
      dsimp only
      rw [hValidRel]
      simp
  · intro dkSeed64 tag pol msg hSig hEk hTag hPol hSeat hCommit hPk hBad
    unfold modeEVerifyBlame
    have hGuardFalse :
        (mc.kemEkFromSeed dkSeed64 != mc.kemEkFromSeed dkSeed64 ||
         msg.ekR != mc.kemEkFromSeed dkSeed64 ||
         msg.slotTag != tag ||
         (msg.claimPolicyCommit != pol || msg.seat != seatCommit.member ||
          msg.commitment56 != seatCommit.encode || msg.seatPkDigest != hash32 "DRGPONB/SEAT-PK/v2" seatAuthPk) ||
         !mc.seatVerify seatAuthPk msg.signedTranscript msg.signature) = false := by
      simp [hEk, hTag, hPol, hSeat, hCommit, hPk, hSig]
    rw [hGuardFalse]
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hDec : mc.kemDecaps dkSeed64 msg.kemCt with
    | none => rfl
    | some k =>
      dsimp only
      cases hSiv : mc.sivOpen k
          (ModeESealedShare.headerAd msg.seat msg.slotTag msg.claimPolicyCommit msg.claimNullifier msg.ekR msg.kemCt msg.commitment56 msg.seatPkDigest)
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
                (mc.sivOpen k (ModeESealedShare.headerAd msg.seat msg.slotTag msg.claimPolicyCommit msg.claimNullifier msg.ekR msg.kemCt msg.commitment56 msg.seatPkDigest)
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

/-- Byte grammar and canonical length checked by `validate_canonical_name`. -/
def canonicalGraduationName (name : Bytes) : Bool :=
  decide (3 ≤ name.length ∧ name.length ≤ 63) &&
  name.head? != some 45 && name.getLast? != some 45 &&
  name.all fun c => decide (97 ≤ c ∧ c ≤ 122) || decide (48 ≤ c ∧ c ≤ 57) || c == 45

def paddedGraduationName (name : Bytes) : Bytes :=
  name.take 64 ++ List.replicate (64 - name.length) 0

/-- `derive_name_key_unchecked`. The length precedes the zero-padded name. -/
def graduationNameKey (name : Bytes) : Bytes :=
  Dsig.Emit.turboShake256List
    ("DRGNAME/KEY/v1".toUTF8.data.toList ++ le 8 name.length ++ paddedGraduationName name) 0x1f 50

theorem graduationNameKey_width (name : Bytes) :
    (paddedGraduationName name).length = 64 ∧ (graduationNameKey name).length = 50 := by
  refine ⟨?_, turboShake256List_length _ _ _⟩
  simp only [paddedGraduationName, List.length_append, List.length_take, List.length_replicate]
  omega

theorem canonicalGraduationName_length {name : Bytes} (valid : canonicalGraduationName name = true) :
    3 ≤ name.length ∧ name.length ≤ 63 := by
  simp only [canonicalGraduationName, Bool.and_eq_true, decide_eq_true_eq] at valid
  exact valid.1.1.1

/-- A payee resolving the original name computes exactly the key used by graduation. -/
theorem graduationNameKey_eq {name : Bytes} (valid : canonicalGraduationName name = true) :
    graduationNameKey name = PanZk.Zkvm.SolanaSquaredPayWord.nameKey name := by
  have len := canonicalGraduationName_length valid
  unfold graduationNameKey paddedGraduationName
  rw [List.take_of_length_le (show name.length ≤ 64 by omega)]
  rfl

/-- The policy, directory entry and authenticated destination must describe
one canonical name, one escrow note and fixed-width recipient fields. -/
def GraduationOpeningWith (deriveKey : Bytes → Bytes) (e : LockedPreOnboardEscrow) (len : Nat)
    (handle salt ek nameKey pin note : Bytes) : Prop :=
  canonicalGraduationName (handle.take len) = true ∧
  (handle.take len).length = len ∧
  paddedGraduationName (handle.take len) = handle ∧
  deriveKey (handle.take len) = nameKey ∧
  salt.length = 32 ∧ ek.length = 32 ∧ pin.length = 32 ∧ note = e.noteCm ∧
  nameKey ≠ List.replicate 50 0 ∧ nameKey ≠ List.replicate 50 255

instance (deriveKey : Bytes → Bytes) (e : LockedPreOnboardEscrow) (len : Nat) (h s ek nk p cm : Bytes) :
    Decidable (GraduationOpeningWith deriveKey e len h s ek nk p cm) := by
  unfold GraduationOpeningWith
  exact inferInstance

/-- Original public-key specialization. -/
abbrev GraduationOpening := GraduationOpeningWith graduationNameKey

#tooth tooth_graduation_padding_and_alphabet :
    canonicalGraduationName [97, 45, 98] = true ∧
    canonicalGraduationName [45, 97, 98] = false ∧
    canonicalGraduationName [97, 98, 45] = false ∧
    canonicalGraduationName [97, 65, 98] = false ∧
    paddedGraduationName [97, 45, 98] ≠ paddedGraduationName [97, 45, 98, 99] := by decide

/-- Public outputs authenticated by the ledger's fixed graduation verifier.
The fact digest binds the private policy opening and destination. The explicit
pin also prevents reusing one proof for another pin without a hash assumption. -/
structure GraduationAttestation where
  nameKey : Bytes
  principalPin : Bytes
  factDigest : Bytes
  deriving DecidableEq

def GraduationAttestation.accepts (verify : Bytes → Option GraduationAttestation)
    (evidence key pin fact : Bytes) : Bool :=
  verify evidence == some ⟨key, pin, fact⟩

theorem GraduationAttestation.accepts_iff
    {verify : Bytes → Option GraduationAttestation} {evidence key pin fact : Bytes} :
    GraduationAttestation.accepts verify evidence key pin fact = true ↔
    verify evidence = some ⟨key, pin, fact⟩ := by
  simp only [GraduationAttestation.accepts, beq_iff_eq]

/-- A verifier accepting evidence under one pin rejects an attempted
substitution even if the fact digest is kept byte-identical. -/
#tooth tooth_graduation_pin_substitution :
    ∃ (verify : Bytes → Option GraduationAttestation) (proof key pin other fact : Bytes),
      pin ≠ other ∧
      GraduationAttestation.accepts verify proof key pin fact = true ∧
      GraduationAttestation.accepts verify proof key other fact = false := by
  exact ⟨fun p => if p == [4] then some ⟨[1], [2], [3]⟩ else none,
    [4], [1], [2], [5], [3], by decide, rfl, rfl⟩

/-- Coupled pre-onboarding + `DRGPOOL5` + `ObliviousDirectory` state for atomic graduation. -/
structure PreOnboardGraduationLedger where
  threshold : Nat
  seats : List ScheduleCommit56
  escrows : List LockedPreOnboardEscrow
  spentEscrowNullifiers : List Bytes
  pool5Notes : List ShieldedPool5Note
  directory : List GraduatedDirectoryEntry
  verifyGraduation : Bytes → Option GraduationAttestation
  /-- Current pin, name, expected sequence, proposed pin and authorization proof. -/
  verifyUpdate : Bytes → Bytes → Nat → Bytes → Bytes → Bool

def unsweptEscrowSum : List LockedPreOnboardEscrow → Nat
  | [] => 0
  | e :: es => (if e.swept then 0 else e.value) + unsweptEscrowSum es

def pool5NoteSum : List ShieldedPool5Note → Nat
  | [] => 0
  | n :: ns => n.value + pool5NoteSum ns

/-- Domain-separated one-time escrow sweep nullifier (`DRGPONB/SWEEPNF/v2`). -/
def escrowSweepNullifier (escrowId : Nat) (slotTau : Tag) (claimPolicyCommit : Bytes) : Bytes :=
  digest50 "DRGPONB/SWEEPNF/v2" [le 8 escrowId, slotTau.bytes, claimPolicyCommit]

/-- Count of distinct committee seats in `seats` with a valid `pqtr_sched` release for `slotTag`. -/
def countValidSeatReleases (mc : ModeECrypto) (seats : List ScheduleCommit56) (slotTag : Tag)
    (rels : List (Nat × Release)) : Nat :=
  ((List.range seats.length).filter fun idx =>
    match seats[idx]? with
    | some c => rels.any fun r => r.1 == idx && verifyPqtrRelease mc c slotTag r.2
    | none => false).length

/-- Atomic claim + graduation transition:
1. Verifies `threshold ≤ countValidSeatReleases` opening the `(t, N)` slot-`τ` claim secret;
2. Requires the ledger verifier to attest this name, pin and notary fact,
   recomputed from the policy opening, escrow nullifier and recipient key.
3. Checks the escrow is unswept, its nullifier `nf` is unspent, and `nameKey` is not yet registered;
4. Atomically marks the escrow swept, records `nf`, mints a `DRGPOOL5` note of exact value `e.value`
   to `claimantPrincipalPin`, and registers `GraduatedDirectoryEntry` at `recordSeq = 1`! -/
def atomicClaimAndGraduateWith (deriveKey : Bytes → Bytes) (mc : ModeECrypto) (st : PreOnboardGraduationLedger)
    (escrowId : Nat) (slotTag : Tag) (rels : List (Nat × Release))
    (origin : WebOrigin) (nameLen : Nat) (canonHandle64 senderSalt32 : Bytes)
    (ekRDigest32 nameKey claimantPrincipalPin freshNoteCm : Bytes)
    (evidence : Bytes) : Option PreOnboardGraduationLedger :=
  match findEscrow st.escrows escrowId with
  | none => none
  | some e =>
    let nf := e.nullifier
    let sweepNf := escrowSweepNullifier e.escrowId e.slotTau e.claimPolicyCommit
    if !e.swept &&
       GraduationAttestation.accepts st.verifyGraduation evidence nameKey claimantPrincipalPin
         (claimFact32 origin nameLen canonHandle64 senderSalt32 nf claimantPrincipalPin ekRDigest32) &&
       slotTag == e.slotTau &&
       claimPolicyCommit50 origin nameLen canonHandle64 senderSalt32 == e.claimPolicyCommit &&
       decide (1 ≤ st.threshold) &&
       decide (st.threshold ≤ countValidSeatReleases mc st.seats slotTag rels) &&
       !st.spentEscrowNullifiers.contains nf &&
       !st.spentEscrowNullifiers.contains sweepNf &&
       !(st.directory.any fun d => d.nameKey == nameKey) &&
       decide (GraduationOpeningWith deriveKey e nameLen canonHandle64 senderSalt32 ekRDigest32
         nameKey claimantPrincipalPin freshNoteCm) then
      some { st with
        escrows := markEscrowSwept st.escrows escrowId
        spentEscrowNullifiers := nf :: sweepNf :: st.spentEscrowNullifiers
        pool5Notes := ⟨freshNoteCm, e.value, claimantPrincipalPin⟩ :: st.pool5Notes
        directory := ⟨nameKey, 1, claimantPrincipalPin, origin, true⟩ :: st.directory }
    else none

/-- The original transition is the specialization for public names. -/
abbrev atomicClaimAndGraduate := atomicClaimAndGraduateWith graduationNameKey

/-- Subsequent directory update after graduation: checked **solely** against the self-custodied
`principalPin` (`Authmesh` / `wallet-authority`) with zero committee seats! -/
def updateGraduatedDirectoryEntry (st : PreOnboardGraduationLedger)
    (nameKey newPrincipalPin : Bytes) (expectedSeq : Nat)
    (evidence : Bytes) : Option (List GraduatedDirectoryEntry) :=
  match st.directory.find? (fun d => d.nameKey == nameKey) with
  | none => none
  | some d =>
    if d.recordSeq == expectedSeq &&
       st.verifyUpdate d.principalPin nameKey expectedSeq newPrincipalPin evidence then
      some (st.directory.map fun x =>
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
theorem graduation_with_key (deriveKey : Bytes → Bytes)
    (mc : ModeECrypto) {st st' : PreOnboardGraduationLedger}
    {escrowId : Nat} {slotTag : Tag} {rels : List (Nat × Release)}
    {origin : WebOrigin} {nameLen : Nat} {canon64 ss ekDig nameKey claimantPin noteCm evidence : Bytes}
    {e : LockedPreOnboardEscrow}
    (hNd : (st.escrows.map (·.escrowId)).Nodup)
    (hFind : findEscrow st.escrows escrowId = some e)
    (hStep : atomicClaimAndGraduateWith deriveKey mc st escrowId slotTag rels origin nameLen canon64 ss
      ekDig nameKey claimantPin noteCm evidence = some st') :
    st.verifyGraduation evidence = some ⟨nameKey, claimantPin,
      claimFact32 origin nameLen canon64 ss e.nullifier claimantPin ekDig⟩ ∧
    GraduationOpeningWith deriveKey e nameLen canon64 ss ekDig nameKey claimantPin noteCm ∧
    nameKey = deriveKey (canon64.take nameLen) ∧
    claimPolicyCommit50 origin nameLen canon64 ss = e.claimPolicyCommit ∧
    slotTag = e.slotTau ∧
    1 ≤ st.threshold ∧ st.threshold ≤ countValidSeatReleases mc st.seats slotTag rels ∧
    (∀ other, other ≠ claimantPin →
      atomicClaimAndGraduateWith deriveKey mc st escrowId slotTag rels origin nameLen canon64 ss
        ekDig nameKey other noteCm evidence = none) ∧
    unsweptEscrowSum st'.escrows + pool5NoteSum st'.pool5Notes =
      unsweptEscrowSum st.escrows + pool5NoteSum st.pool5Notes ∧
    st'.pool5Notes = ⟨noteCm, e.value, claimantPin⟩ :: st.pool5Notes ∧
    ⟨noteCm, e.value, claimantPin⟩ ∈ st'.pool5Notes ∧
    st'.directory.find? (fun d => d.nameKey == nameKey) =
      some ⟨nameKey, 1, claimantPin, origin, true⟩ ∧
    (∀ nextPin seq auth,
      (updateGraduatedDirectoryEntry st' nameKey nextPin seq auth).isSome = true ↔
      1 = seq ∧ st.verifyUpdate claimantPin nameKey seq nextPin auth = true) ∧
    (∀ tag2 rels2 o2 len2 h64_2 ss2 ek2 nk2 pin2 cm2 zk2,
      atomicClaimAndGraduateWith deriveKey mc st' escrowId tag2 rels2 o2 len2 h64_2 ss2 ek2 nk2 pin2 cm2 zk2 = none) := by
  unfold atomicClaimAndGraduateWith at hStep
  rw [hFind] at hStep
  dsimp only at hStep
  split at hStep
  · rename_i hCond
    cases hStep
    simp only [Bool.and_eq_true, Bool.not_eq_true', GraduationAttestation.accepts_iff,
      beq_iff_eq, decide_eq_true_eq] at hCond
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hUnswept, hFact⟩, hSlot⟩, hPolicy⟩, hPos⟩, hQuorum⟩, _⟩, _⟩, _⟩, hOpening⟩ := hCond
    have hSum := unsweptEscrowSum_markSwept st.escrows escrowId e hNd hFind hUnswept
    refine ⟨hFact, hOpening, hOpening.2.2.2.1.symm,
      hPolicy, hSlot, hPos, hQuorum, ?_, ?_, rfl, List.mem_cons_self, ?_, ?_, ?_⟩
    · intro other hne
      simp [atomicClaimAndGraduateWith, hFind, GraduationAttestation.accepts, hFact, Ne.symm hne]
    · simp only [pool5NoteSum]
      omega
    · simp
    · intro nextPin seq auth
      simp [updateGraduatedDirectoryEntry]
    · intro tag2 rels2 o2 len2 h64_2 ss2 ek2 nk2 pin2 cm2 zk2
      unfold atomicClaimAndGraduateWith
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

/-- Compatibility theorem for the original public directory. -/
theorem graduation_conserves_value_and_pins_self_custody
    (mc : ModeECrypto) {st st' : PreOnboardGraduationLedger}
    {escrowId : Nat} {slotTag : Tag} {rels : List (Nat × Release)}
    {origin : WebOrigin} {nameLen : Nat} {canon64 ss ekDig nameKey claimantPin noteCm evidence : Bytes}
    {e : LockedPreOnboardEscrow}
    (hNd : (st.escrows.map (·.escrowId)).Nodup)
    (hFind : findEscrow st.escrows escrowId = some e)
    (hStep : atomicClaimAndGraduate mc st escrowId slotTag rels origin nameLen canon64 ss
      ekDig nameKey claimantPin noteCm evidence = some st') :
    st.verifyGraduation evidence = some ⟨nameKey, claimantPin,
      claimFact32 origin nameLen canon64 ss e.nullifier claimantPin ekDig⟩ ∧
    GraduationOpening e nameLen canon64 ss ekDig nameKey claimantPin noteCm ∧
    nameKey = PanZk.Zkvm.SolanaSquaredPayWord.nameKey (canon64.take nameLen) ∧
    claimPolicyCommit50 origin nameLen canon64 ss = e.claimPolicyCommit ∧
    slotTag = e.slotTau ∧
    1 ≤ st.threshold ∧ st.threshold ≤ countValidSeatReleases mc st.seats slotTag rels ∧
    (∀ other, other ≠ claimantPin →
      atomicClaimAndGraduate mc st escrowId slotTag rels origin nameLen canon64 ss
        ekDig nameKey other noteCm evidence = none) ∧
    unsweptEscrowSum st'.escrows + pool5NoteSum st'.pool5Notes =
      unsweptEscrowSum st.escrows + pool5NoteSum st.pool5Notes ∧
    st'.pool5Notes = ⟨noteCm, e.value, claimantPin⟩ :: st.pool5Notes ∧
    ⟨noteCm, e.value, claimantPin⟩ ∈ st'.pool5Notes ∧
    st'.directory.find? (fun d => d.nameKey == nameKey) =
      some ⟨nameKey, 1, claimantPin, origin, true⟩ ∧
    (∀ nextPin seq auth,
      (updateGraduatedDirectoryEntry st' nameKey nextPin seq auth).isSome = true ↔
      1 = seq ∧ st.verifyUpdate claimantPin nameKey seq nextPin auth = true) ∧
    (∀ tag2 rels2 o2 len2 h64_2 ss2 ek2 nk2 pin2 cm2 zk2,
      atomicClaimAndGraduate mc st' escrowId tag2 rels2 o2 len2 h64_2 ss2 ek2 nk2 pin2 cm2 zk2 = none) := by
  obtain ⟨fact, opening, key, rest⟩ :=
    graduation_with_key graduationNameKey mc hNd hFind hStep
  exact ⟨fact, opening, key.trans (graduationNameKey_eq opening.1), rest⟩

def SendTarget.forName (origin : WebOrigin) (name : Bytes) : SendTarget :=
  ⟨origin, name.length, paddedGraduationName name⟩

def PolicyConflict (x y : Bytes) : Prop :=
  x ≠ y ∧ Dsig.Emit.turboShake256List x 0x1f 50 = Dsig.Emit.turboShake256List y 0x1f 50

def OriginConflict (x y : WebOrigin) : Prop :=
  x.encode ≠ y.encode ∧ originHostDigest x = originHostDigest y

/-- Graduation registers the canonical name from the send and issues the original
note to the attested pin. A different opening of the same anchor
identifies distinct inputs to either the policy hash or the origin hash. -/
theorem graduation_of_send {n : Nat} (schedule : SendSchedule n)
    (source : WebOrigin) (name : Bytes) (salt : Fin (2 ^ 256)) (i : Fin n) (ct : Bytes)
    (canonical : canonicalGraduationName name = true)
    (mc : ModeECrypto) {st st' : PreOnboardGraduationLedger}
    {escrowId : Nat} {slotTag : Tag} {rels : List (Nat × Release)}
    {origin : WebOrigin} {nameLen : Nat} {canon64 ss ekDig nameKey claimantPin noteCm evidence : Bytes}
    {e : LockedPreOnboardEscrow}
    (sent : sendNoteSeed schedule (SendTarget.forName source name) (finProdJoin salt i) =
      [.publishDA ct, .post ⟨e.slotTau, e.claimPolicyCommit, e.ctDaDigest, e.noteCm, e.value⟩])
    (hNd : (st.escrows.map (·.escrowId)).Nodup)
    (hFind : findEscrow st.escrows escrowId = some e)
    (hStep : atomicClaimAndGraduate mc st escrowId slotTag rels origin nameLen canon64 ss
      ekDig nameKey claimantPin noteCm evidence = some st') :
    PolicyConflict (claimPolicyPreimage source name.length (paddedGraduationName name) (le 32 salt.val))
      (claimPolicyPreimage origin nameLen canon64 ss) ∨ OriginConflict source origin ∨
    (source = origin ∧ nameLen = name.length ∧ canon64 = paddedGraduationName name ∧ ss = le 32 salt.val ∧
      nameKey = PanZk.Zkvm.SolanaSquaredPayWord.nameKey name ∧
      st'.directory.find? (fun d => d.nameKey == PanZk.Zkvm.SolanaSquaredPayWord.nameKey name) =
        some ⟨nameKey, 1, claimantPin, source, true⟩ ∧
      st'.pool5Notes = ⟨e.noteCm, schedule.value, claimantPin⟩ :: st.pool5Notes ∧
      st.verifyGraduation evidence = some ⟨nameKey, claimantPin,
        claimFact32 source name.length (paddedGraduationName name) (le 32 salt.val)
          e.nullifier claimantPin ekDig⟩) := by
  obtain ⟨fact, opening, _, policy, _, _, _, _, _, paid, _, entry, _⟩ :=
    graduation_conserves_value_and_pins_self_custody mc hNd hFind hStep
  rw [sendNoteSeed, Dist.bind_apply_join] at sent
  simp only [sealNoteSeed, List.cons.injEq, SendEvent.publishDA.injEq, SendEvent.post.injEq,
    PreOnboardOnChainAnchor.mk.injEq, and_true] at sent
  obtain ⟨_, _, same, _, _, value⟩ := sent
  have equal : claimPolicyCommit50 source name.length (paddedGraduationName name) (le 32 salt.val) =
      claimPolicyCommit50 origin nameLen canon64 ss := same.trans policy.symm
  by_cases h : claimPolicyPreimage source name.length (paddedGraduationName name) (le 32 salt.val) =
      claimPolicyPreimage origin nameLen canon64 ss
  · right
    obtain ⟨valid, len, pad, key, saltWidth, _, _, note, _⟩ := opening
    have limit := canonicalGraduationName_length canonical
    have actual := canonicalGraduationName_length valid
    obtain ⟨orig, size, handle, saltEq⟩ := claimPolicyPreimage_inj (by omega) (by omega)
      (graduationNameKey_width _).1 (by rw [← pad]; exact (graduationNameKey_width _).1)
      (le_length _ _) saltWidth h
    by_cases eq : source = origin
    · right
      have recovered : canon64.take nameLen = name := by
        rw [← size, ← handle, paddedGraduationName, List.take_of_length_le (show name.length ≤ 64 by omega)]
        exact List.take_left
      rw [recovered] at key
      have keyEq := key.symm.trans (graduationNameKey_eq canonical)
      refine ⟨eq, size.symm, handle.symm, saltEq.symm, keyEq, ?_, ?_, ?_⟩
      · rw [← keyEq, eq]; exact entry
      · rw [← note, value]; exact paid
      · rw [eq, size, handle, saltEq]; exact fact
    · exact .inl ⟨fun e => eq (WebOrigin.encode_inj e), orig⟩
  · exact .inl ⟨h, equal⟩

#assert_std_axioms canonicalGraduationName_length graduationNameKey_eq graduation_of_send
#assert_std_axioms
  ScheduleCommit56.ofWire_fits
  ScheduleCommit56.encode_length
  ScheduleCommit56.encode_inj
  squeezeByteList_length
  turboShake256List_length
  frame_inj
  WebOrigin.encode_inj
  tag_wire_length
  claimPolicyPreimage_length
  claimPolicyPreimage_inj
  claimPolicyCommit50_length
  claimNullifier32_length
  finXor_invol_left
  policyNat_roundtrip
  freshPolicy_zero
  freshPolicy_eq
  freshPolicy_uniform
  sendAfterOracle_eq
  sealNoteSeed_bound
  sendNoteSeed_policy_bound
  tooth_interactive_send_requires_signature
  no_coupling_of_distinct_handles
  tooth_clear_handle_breaks_send_privacy
  silent_preonboard_zero_send_leak_pRHL
  boardStep_true_mono
  boardRuns_true_mono
  findClaim_bump
  boardRuns_preserve_approval
  rule1_approve_time_incarnation_blocks_quiet_stall
  tooth_post_sweep_incarnation_allows_quiet_stall
  initialSeat_wal
  seatRuns_from_initial
  seatEmit_true_preserves_inv
  refund_expired_once_to_sender
  refund_goes_to_sender_at_expiry
  sibling_locks_both_claimable
  tooth_late_retry_until_swept
  seat_requires_approved_lock
  ruleP_puncture_prevents_cross_policy_slot_reuse
  seatRuns_true_preserves_inv
  cached_reply_after_any_run
  tooth_unpunctured_slot_reuse_cross_decrypts
  modeE_opt_in_blame_honest_never_slashed_and_bad_seed_convicted
  graduationNameKey_width
  tooth_graduation_padding_and_alphabet
  GraduationAttestation.accepts_iff
  tooth_graduation_pin_substitution
  unsweptEscrowSum_markSwept
  graduation_conserves_value_and_pins_self_custody

/-! ## A graduation that happens

Every statement above that takes a `ModeECrypto` or a successful `atomicClaimAndGraduate` says
nothing until one exists. `fixtureCrypto` meets the interface (its release codec is unary and
self-delimiting, so it reads back), and `fixtureLedger` holds one escrow sent to the name `abc`
at `example.org`, one seat and a verifier that attests one piece of evidence. Nothing in the
fixture is secret or binding: it shows that the checks of a graduation can all pass together,
and which single change makes each of them fail. -/

section GraduationRun

/-- `n` ones and a zero. -/
def unary (n : Nat) : Bytes := List.replicate n 1 ++ [0]

theorem unary_zero_append (x : Bytes) : unary 0 ++ x = 0 :: x := rfl

theorem unary_succ_append (n : Nat) (x : Bytes) : unary (n + 1) ++ x = 1 :: (unary n ++ x) := by
  simp [unary, List.replicate_succ]

theorem unary_append_inj : ∀ (n m : Nat) (x y : Bytes), unary n ++ x = unary m ++ y → n = m ∧ x = y
  | 0, 0, x, y, h => by
    rw [unary_zero_append, unary_zero_append] at h
    exact ⟨rfl, (List.cons.inj h).2⟩
  | 0, m + 1, x, y, h => by
    rw [unary_zero_append, unary_succ_append] at h
    exact absurd (List.cons.inj h).1 (by decide)
  | n + 1, 0, x, y, h => by
    rw [unary_succ_append, unary_zero_append] at h
    exact absurd (List.cons.inj h).1 (by decide)
  | n + 1, m + 1, x, y, h => by
    rw [unary_succ_append, unary_succ_append] at h
    obtain ⟨e, r⟩ := unary_append_inj n m x y (List.cons.inj h).2
    exact ⟨by rw [e], r⟩

theorem unaryList_append_inj : ∀ (a b : List Nat) (x y : Bytes), a.length = b.length →
    a.flatMap unary ++ x = b.flatMap unary ++ y → a = b ∧ x = y
  | [], [], _, _, _, h => ⟨rfl, h⟩
  | [], _ :: _, _, _, hl, _ => by simp at hl
  | _ :: _, [], _, _, hl, _ => by simp at hl
  | p :: a, q :: b, x, y, hl, h => by
    simp only [List.flatMap_cons, List.append_assoc] at h
    obtain ⟨e, r⟩ := unary_append_inj p q _ _ h
    obtain ⟨e', r'⟩ := unaryList_append_inj a b x y (by simpa using hl) r
    exact ⟨by rw [e, e'], r'⟩

/-- A release on the wire: every number in unary, the seed and the path behind their lengths. -/
def releaseWire (r : Release) : Bytes :=
  unary r.member ++ (unary r.seed.length ++ (r.seed ++ (unary r.keyHash ++ (unary r.index ++
    (unary r.path.length ++ (r.path.flatMap unary ++ []))))))

theorem releaseWire_inj {a b : Release} (h : releaseWire a = releaseWire b) : a = b := by
  obtain ⟨m, s, k, i, p⟩ := a
  obtain ⟨m', s', k', i', p'⟩ := b
  simp only [releaseWire] at h
  obtain ⟨hm, h1⟩ := unary_append_inj _ _ _ _ h
  obtain ⟨hs, h2⟩ := unary_append_inj _ _ _ _ h1
  obtain ⟨hseed, h3⟩ := List.append_inj h2 hs
  obtain ⟨hk, h4⟩ := unary_append_inj _ _ _ _ h3
  obtain ⟨hi, h5⟩ := unary_append_inj _ _ _ _ h4
  obtain ⟨hp, h6⟩ := unary_append_inj _ _ _ _ h5
  obtain ⟨hpath, _⟩ := unaryList_append_inj _ _ _ _ hp h6
  rw [hm, hseed, hk, hi, hpath]

open Classical in
/-- The release a wire string is of, when it is of one. -/
noncomputable def releaseUnwire (b : Bytes) : Option Release :=
  if h : ∃ r, releaseWire r = b then some (Classical.choose h) else none

open Classical in
theorem releaseUnwire_wire (r : Release) : releaseUnwire (releaseWire r) = some r := by
  have h : ∃ r', releaseWire r' = releaseWire r := ⟨r, rfl⟩
  rw [releaseUnwire, dif_pos h]
  exact congrArg some (releaseWire_inj (Classical.choose_spec h))

/-- **`ModeECrypto` is inhabited.** Keys are their seeds, sealing is the identity, every signature
verifies, and a schedule hashes a string to its length. -/
noncomputable def fixtureCrypto : ModeECrypto where
  kemEkFromSeed := id
  kemEncaps _ _ := ([], [])
  kemDecaps _ _ := some []
  kemCorrect _ _ := rfl
  sivSeal _ _ pt := ([], pt)
  sivOpen _ _ _ body := some body
  sivCorrect _ _ _ := rfl
  encodeRelease := releaseWire
  decodeRelease := releaseUnwire
  releaseCodecRoundtrip := releaseUnwire_wire
  schedHash b := b.length
  kemKeyHashOfSeed _ := 0
  seatSign _ _ := []
  seatVerify _ _ _ := true
  seatSignCorrect _ _ _ _ := rfl

def fixtureOrigin : WebOrigin := .domain "example.org".toUTF8.data.toList
def fixtureName : Bytes := [97, 98, 99]
def fixtureHandle : Bytes := paddedGraduationName fixtureName
def fixtureSalt : Bytes := List.replicate 32 0
def fixtureEk : Bytes := List.replicate 32 0
def fixturePin : Bytes := List.replicate 32 1
def fixtureEvidence : Bytes := [7]

/-- The escrow of `exampleLock 10 100`, sent to `abc` at `example.org`. -/
def fixtureEscrow : LockedPreOnboardEscrow :=
  { exampleLock 10 100 with
    claimPolicyCommit := claimPolicyCommit50 fixtureOrigin 3 fixtureHandle fixtureSalt }

def fixtureRelease : Release := ⟨1, List.replicate 64 0, 0, 0, []⟩

/-- One seat, whose schedule has the single leaf that `fixtureRelease` opens at the escrow's lane. -/
def fixtureSeat : ScheduleCommit56 :=
  ⟨1, 42, 7, 1, (GuardedWallet.leafBytes 1 fixtureEscrow.slotTau 64 0).length⟩

def fixtureFact (pin : Bytes) : Bytes :=
  claimFact32 fixtureOrigin 3 fixtureHandle fixtureSalt fixtureEscrow.nullifier pin fixtureEk

/-- The verifier attests one piece of evidence, for this name, this pin and this fact. A directory
entry is changed by whoever shows its present pin. -/
def fixtureLedger : PreOnboardGraduationLedger where
  threshold := 1
  seats := [fixtureSeat]
  escrows := [fixtureEscrow]
  spentEscrowNullifiers := []
  pool5Notes := []
  directory := []
  verifyGraduation ev :=
    if ev = fixtureEvidence then some ⟨graduationNameKey fixtureName, fixturePin, fixtureFact fixturePin⟩
    else none
  verifyUpdate current _ _ _ auth := auth == current

/-- The claim, with the pin, the releases and the evidence left open. -/
noncomputable def fixtureClaim (pin : Bytes) (rels : List (Nat × Release)) (evidence : Bytes) :
    Option PreOnboardGraduationLedger :=
  atomicClaimAndGraduate fixtureCrypto fixtureLedger 10 fixtureEscrow.slotTau rels fixtureOrigin 3
    fixtureHandle fixtureSalt fixtureEk (graduationNameKey fixtureName) pin fixtureEscrow.noteCm evidence

/-- **The graduation goes through, and each of its three authorities is needed.** With the seat's
release, the attested pin and the evidence, the claim succeeds. Without the release the threshold is
not met; with another pin, or other evidence, the verifier's attestation does not match. -/
#tooth tooth_graduation_runs :
    (fixtureClaim fixturePin [(0, fixtureRelease)] fixtureEvidence).isSome = true ∧
    fixtureClaim fixturePin [] fixtureEvidence = none ∧
    fixtureClaim (List.replicate 32 2) [(0, fixtureRelease)] fixtureEvidence = none ∧
    fixtureClaim fixturePin [(0, fixtureRelease)] [8] = none := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> kernel_decide

/-- **`graduation_conserves_value_and_pins_self_custody` applies to a run.** Its three hypotheses hold
of the fixture, and what it concludes is then true of a ledger that exists: the escrow's 50 are a
note of the attested pin, the name is in the directory under that pin, and the claim cannot be made
again. -/
theorem fixture_graduation :
    ∃ st', fixtureClaim fixturePin [(0, fixtureRelease)] fixtureEvidence = some st' ∧
      st'.pool5Notes = [⟨fixtureEscrow.noteCm, 50, fixturePin⟩] ∧
      unsweptEscrowSum st'.escrows + pool5NoteSum st'.pool5Notes = 50 ∧
      st'.directory.find? (fun d => d.nameKey == graduationNameKey fixtureName) =
        some ⟨graduationNameKey fixtureName, 1, fixturePin, fixtureOrigin, true⟩ ∧
      graduationNameKey fixtureName = PanZk.Zkvm.SolanaSquaredPayWord.nameKey fixtureName ∧
      (∀ pin rels evidence, atomicClaimAndGraduate fixtureCrypto st' 10 fixtureEscrow.slotTau rels
        fixtureOrigin 3 fixtureHandle fixtureSalt fixtureEk (graduationNameKey fixtureName) pin
        fixtureEscrow.noteCm evidence = none) := by
  obtain ⟨st', run⟩ := Option.isSome_iff_exists.mp tooth_graduation_runs.1
  have nd : (fixtureLedger.escrows.map (·.escrowId)).Nodup := by
    show ([fixtureEscrow].map (·.escrowId)).Nodup
    simp
  have found : findEscrow fixtureLedger.escrows 10 = some fixtureEscrow := by
    simp [findEscrow, fixtureLedger, fixtureEscrow, exampleLock]
  obtain ⟨_, _, key, _, _, _, _, _, sum, notes, _, entry, _, again⟩ :=
    graduation_conserves_value_and_pins_self_custody fixtureCrypto nd found run
  refine ⟨st', run, notes, ?_, entry, ?_, fun pin rels evidence => again _ _ _ _ _ _ _ _ _ _ _⟩
  · rw [sum]
    show (if fixtureEscrow.swept then 0 else fixtureEscrow.value) + 0 + 0 = 50
    rfl
  · exact key

end GraduationRun

#assert_std_axioms unary_append_inj unaryList_append_inj releaseWire_inj releaseUnwire_wire
  tooth_graduation_runs fixture_graduation

end PanZk.Bushel.SilentPreOnboarding
