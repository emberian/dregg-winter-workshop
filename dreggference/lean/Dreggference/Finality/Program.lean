-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Finality.Scalar
import Dreggference.Finality.Authority
import Dreggference.Finality.HeadBytes
import Dreggference.Finality.Settlement
import Dreggference.Finality.Fork

namespace Dreggference.Finality.Program
open HeadBytes
set_option autoImplicit false

structure Observations where
  fulu : Bool
  finality : Bool
  attested : Bool
  bls : Bool
  shape : Bool

def bit (b : Bool) : UInt8 := if b then 1 else 0

def Observations.mask (f : Observations) : UInt8 :=
  Scalar.observedMask (bit f.fulu) (bit f.finality) (bit f.attested) (bit f.bls) (bit f.shape)

theorem complete (f : Observations) :
    f.mask.toNat = 31 ↔ f.fulu ∧ f.finality ∧ f.attested ∧ f.bls ∧ f.shape := by
  rcases f with ⟨a,b,c,d,e⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

structure Report where
  vote : Vote
  facts : Observations

inductive Route where
  | same (final : Report)
  | cross (handoff : Report) (successor : Nat) (final : Report)

structure Input where
  current : Nat
  route : Route

def Route.last : Route → Vote
  | .same v | .cross _ _ v => v.vote

def pass (k : Clock) (a : Head) (previous stage : Nat) (r : Report) : Bool :=
  Scalar.decideNat k.window k.fork a.slot a.observed previous stage r.vote.signature
    r.vote.attested r.vote.finalized r.vote.count r.facts.mask.toNat == 0

def evaluate (k : Clock) (a : Head) (i : Input) : Option Vote :=
  match i.route with
  | .same r => if pass k a a.slot 0 r then some r.vote else none
  | .cross r _ t =>
    if pass k a a.slot 1 r && pass k a r.vote.finalized 2 t then some t.vote else none

def publish (k : Clock) (raw expected : Bytes) (i : Input) : Option Bytes := do
  let (_, prior) ← decode raw
  commit raw expected (evaluate k prior i)

/-- What the receiver's observation bits stand for: the BLS bit means the
aggregate verified for the selected committee (`auth.signed`), and the
Fulu, attested and finality bits together mean the update's branches
open (`auth.opens`). The native receiver discharges this for each
observation with blst and the SSZ checks of consensus/src/bin/eth_replay;
the pure profile path below rechecks the observations using the profile's
key decoder, hash and signature verifier. -/
def Faithful (auth : Authority) (lane c : Nat) (r : Report) : Prop :=
  (r.facts.bls → auth.signed lane c r.vote) ∧
  (r.facts.fulu → r.facts.attested → r.facts.finality → auth.opens r.vote)

def Linked (auth : Authority) (a : Head) (i : Input) : Prop :=
  auth.current a i.current ∧
  match i.route with
  | .same r => Faithful auth a.lane i.current r
  | .cross r c t =>
    Faithful auth a.lane i.current r ∧ (r.facts.shape → auth.next r.vote c) ∧
    Faithful auth a.lane c t

variable {auth : Authority} {a h : Head} {r : Report} {c p j : Nat} {i : Input} {v : Vote}

/-- Recompute the three cryptographic observations from the decoded packet.
A failed observation may be reported faithfully too. Only a successful
scalar decision will use it to authorize publication. -/
def checkReport (profile : Fulu.Profile) (lane id : Nat) (r : Report) : Bool :=
  (Fulu.checkSignature profile lane id r.vote == r.facts.bls) &&
  ((profile.packet r.vote).attested.check profile.hash == r.facts.attested) &&
  (Fulu.checkFinality profile r.vote == r.facts.finality)

theorem faithful_of_check {profile : Fulu.Profile} {lane : Nat}
    (ok : checkReport profile lane c r = true) :
    Faithful (Fulu.authority profile) lane c r := by
  simp only [checkReport, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨sig, att⟩, fin⟩ := ok
  exact ⟨fun h => Fulu.signed_of_check (sig.trans h),
    fun _ ha hf => Fulu.opens_of_check (att.trans ha) (fin.trans hf)⟩

/-- The bootstrap belongs to the prior head. In a rotation only the
handoff's attested state can authorize the final report's committee.
The wrapper's fork and final-only shape are parsed by the transport. -/
def checkInput (profile : Fulu.Profile) (a : Head) (i : Input) : Bool :=
  Fulu.checkCurrent profile a i.current &&
    match i.route with
    | .same r => checkReport profile a.lane i.current r
    | .cross r d t =>
      checkReport profile a.lane i.current r &&
      (Fulu.checkNext profile r.vote d == r.facts.shape) &&
      checkReport profile a.lane d t

theorem linked_of_check {profile : Fulu.Profile} (ok : checkInput profile a i = true) :
    Linked (Fulu.authority profile) a i := by
  unfold checkInput at ok
  obtain ⟨current, route⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨Fulu.current_of_check current, ?_⟩
  cases e : i.route with
  | same r =>
    rw [e] at route
    exact faithful_of_check route
  | cross r d t =>
    rw [e] at route
    simp only [Bool.and_eq_true, beq_iff_eq] at route
    obtain ⟨⟨first, rotates⟩, last⟩ := route
    exact ⟨faithful_of_check first, fun h => Fulu.next_of_check (rotates.trans h),
      faithful_of_check last⟩

/-- Order and the complete mask are consequences of the scalar decision
alone, before interpreting the observations. -/
theorem pass_ordered {k : Clock} (ok : pass k a p j r = true) :
    Ordered k a p (a.slot / 8192 + if j = 2 then 1 else 0) r.vote ∧
    r.facts.mask.toNat = 31 := by
  simp only [pass, beq_iff_eq, Scalar.decideNat_eq_zero_iff] at ok
  obtain ⟨⟨x,y⟩,⟨s,t,f,d⟩,⟨_,m,n,l⟩,⟨q,w⟩,u,g⟩ := ok
  exact ⟨⟨x, by omega,d,f,t,s,m,n,l,q,w,u⟩,g⟩

theorem pass_sound (e : Faithful auth a.lane c r) (ok : pass auth.clock a p j r) :
    Ordered auth.clock a p (a.slot / 8192 + if j = 2 then 1 else 0) r.vote ∧
    auth.signed a.lane c r.vote ∧ auth.opens r.vote ∧ r.facts.shape := by
  obtain ⟨order, mask⟩ := pass_ordered ok
  obtain ⟨fork,fin,att,bls,shape⟩ := (complete _).mp mask
  exact ⟨order,e.1 bls,e.2 fork att fin,shape⟩

theorem abi (k : Clock) (a : Head) (p j : Nat) (r : Report)
    (bounds : k.window < 2^64 ∧ k.fork < 2^64 ∧ a.slot < 2^64 ∧ a.observed < 2^64 ∧ p < 2^64 ∧ j < 2^8 ∧
      r.vote.signature < 2^64 ∧ r.vote.attested < 2^64 ∧ r.vote.finalized < 2^64 ∧
      r.vote.count < 2^64) :
    pass k a p j r = true ↔ Scalar.observed64 k.window.toUInt64 k.fork.toUInt64 a.slot.toUInt64 a.observed.toUInt64
      p.toUInt64 j.toUInt8 r.vote.signature.toUInt64 r.vote.attested.toUInt64
      r.vote.finalized.toUInt64 r.vote.count.toUInt64 (bit r.facts.fulu)
      (bit r.facts.finality) (bit r.facts.attested) (bit r.facts.bls) (bit r.facts.shape) = 0 := by
  obtain ⟨hw, hk, ha, ho, hp, hj, hs, ht, hf, hn⟩ := bounds
  rw [Scalar.observed64, Scalar.decide64_eq_zero_iff]
  simp only [pass, Observations.mask, beq_iff_eq, Scalar.decideNat_eq_zero_iff, Nat.toUInt64,
    Nat.toUInt8, UInt64.toNat_ofNat', UInt8.toNat_ofNat', Nat.mod_eq_of_lt hw, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt ho, Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt hj,
    Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt hf, Nat.mod_eq_of_lt hn]

theorem accepted (link : Linked auth a i) (ok : evaluate auth.clock a i = some v) :
    v = i.route.last ∧ Step auth a (a.install v) := by
  rcases i with ⟨c, route⟩
  rcases route with r | ⟨r,d,t⟩
  · simp only [Linked, evaluate, Route.last] at link ok ⊢
    split at ok
    · next hit =>
      obtain ⟨order, signed, opened, _⟩ := pass_sound link.2 hit
      cases ok
      exact ⟨rfl, .direct link.1 order signed opened⟩
    · contradiction
  · simp only [Linked, evaluate, Route.last] at link ok ⊢
    split at ok
    · next hit =>
      obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp hit
      obtain ⟨o1,s1,x1,next⟩ := pass_sound link.2.1 h1
      obtain ⟨o2,s2,x2,_⟩ := pass_sound link.2.2.2 h2
      cases ok
      exact ⟨rfl, .rotate link.1 o1 s1 x1 (link.2.2.1 next) o2 s2 x2⟩
    · contradiction

/-- A complete admission decision on the decoded profile and reports. -/
def admit (profile : Fulu.Profile) (a : Head) (i : Input) : Option Vote :=
  if checkInput profile a i then evaluate profile.clock a i else none

theorem admit_sound {profile : Fulu.Profile} (ok : admit profile a i = some v) :
    v = i.route.last ∧ Step (Fulu.authority profile) a (a.install v) := by
  unfold admit at ok
  split at ok
  · next checked => exact accepted (linked_of_check checked) ok
  · contradiction

variable {raw expected out : Bytes} {tagged : Bool}

theorem publish_sound (old : decode raw = some (tagged,a))
    (link : Linked auth a i) (ok : publish auth.clock raw expected i = some out) :
    let v := i.route.last
    Step auth a (a.install v) ∧ expected = be 32 v.block ∧
    out = encode true (a.install v) ∧
    readAdapter out = some (scope (a.install v),v.block) := by
  simp only [publish, old, Option.bind_eq_bind, Option.bind_some] at ok
  obtain ⟨f, prior, v, readback, decision, fit, target, written⟩ := commit_exact.mp ok
  rw [old] at readback
  cases readback
  obtain ⟨rfl', step⟩ := accepted link decision
  subst v
  exact ⟨step,target,written,by rw [written, readAdapter_encode true fit]; rfl⟩

open Dreggference.InterchainConservation
variable {consensus : Fork.Consensus} {registry : Fork.Registry consensus}
  {anchor : Head} {ledger ledger' : VerifiedTipLedger} {state state' : MultichainState}
  {rules : Settlement.Rules} {chains : List Nat} {genesis intent vk : Nat}
  {fields : SpineTipFieldsSpec} {claim : TargetFillRecord}

/-- Tie the actual byte read and the native verdict to the same escrow transition.
A successful observation alone creates no ledger entry. -/
def deliver (old : decode raw = some (tagged,a)) (link : Linked auth a i)
    (expected out : Bytes) (rules : Settlement.Rules) (chains : List Nat)
    (ledger : VerifiedTipLedger) (state : MultichainState) (intent : Nat)
    (fields : SpineTipFieldsSpec) (claim : TargetFillRecord) (vk : Nat) :=
  if accepted : publish auth.clock raw expected i = some out then
    Settlement.settle rules (publish_sound old link accepted).1 chains
      ledger state intent fields claim vk
  else none

theorem delivered (old : decode raw = some (tagged,a)) (link : Linked auth a i)
    (initial : Fork.Enrolled registry anchor) (previous : Chain auth anchor a)
    (checked : Fork.Checks registry auth)
    (hc : chains.Nodup) (funds : Settlement.Backed chains rules.asset genesis ledger state)
    (ok : deliver old link expected out rules chains ledger state intent fields claim vk =
      some (ledger',state')) :
    let head := a.install i.route.last
    Chain auth anchor head ∧ Fork.Enrolled registry head ∧
    expected = be 32 head.block ∧ readAdapter out = some (scope head, head.block) ∧
    Settlement.Ready rules head ledger intent fields claim vk ∧
    Settlement.Effects rules chains genesis intent claim fields ledger state ledger' state' ∧
    ∀ tail, let later := runInterchainTrace chains state' tail
      MultichainInvariant chains later ∧
      (∀ replacement, stepInterchain chains later (.settleOriginViaSpine intent replacement) = none) ∧
      stepInterchain chains later (.reclaimExpiredOrigin intent) = none := by
  unfold deliver at ok
  split at ok
  · next written =>
    obtain ⟨step,target,_,reading⟩ := publish_sound old link written
    have trace := previous.snoc step
    obtain ⟨ready, paid⟩ := Settlement.settlement_sound hc funds ok
    exact ⟨trace, Fork.chain_enrolled checked initial trace, target, reading,
      ready, paid, Settlement.after_payment hc funds ok⟩
  · contradiction

end Dreggference.Finality.Program

#assert_std_axioms
  Dreggference.Finality.Program.complete
  Dreggference.Finality.Program.faithful_of_check
  Dreggference.Finality.Program.linked_of_check
  Dreggference.Finality.Program.admit_sound
  Dreggference.Finality.Program.pass_sound
  Dreggference.Finality.Program.abi
  Dreggference.Finality.Program.accepted
  Dreggference.Finality.Program.publish_sound
  Dreggference.Finality.Program.delivered
