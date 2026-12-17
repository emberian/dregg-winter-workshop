-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Finality.Scalar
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
Lean proves only what follows from the bits. No premise requires a
verifier to accept a particular vote. -/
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

theorem pass_sound (e : Faithful auth a.lane c r) (ok : pass auth.clock a p j r) :
    Ordered auth.clock a p (a.slot / 8192 + if j = 2 then 1 else 0) r.vote ∧
    auth.signed a.lane c r.vote ∧ auth.opens r.vote ∧ r.facts.shape := by
  simp only [pass, beq_iff_eq, Scalar.decideNat_eq_zero_iff] at ok
  obtain ⟨⟨x,y⟩,⟨s,t,f,d⟩,⟨_,m,n,l⟩,⟨q,w⟩,u,g⟩ := ok
  obtain ⟨fork,fin,att,bls,shape⟩ := (complete _).mp g
  exact ⟨⟨x, by omega,d,f,t,s,m,n,l,q,w,u⟩,e.1 bls,e.2 fork att fin,shape⟩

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
  Dreggference.Finality.Program.pass_sound
  Dreggference.Finality.Program.abi
  Dreggference.Finality.Program.accepted
  Dreggference.Finality.Program.publish_sound
  Dreggference.Finality.Program.delivered
