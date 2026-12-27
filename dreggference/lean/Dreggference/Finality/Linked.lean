-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Finality.Authority
import Dreggference.Finality.Program
import Dreggference.Finality.Receipt
import Dreggference.Finality.Transport

/-! One order, one receipt, one publication and the corresponding ledger
effect. A header, even a finalized one, is never a receipt by itself. -/
namespace Dreggference.Finality.Linked
open HeadBytes Dreggference.InterchainConservation
set_option autoImplicit false

structure Witness where
  prior : Bytes
  expected : Bytes
  update : Program.Input
  bundle : Bytes
  payment : Bytes

structure Result where
  reader : Funded.Trace
  receipt : Receipt.VerifiedFill
  ledger : VerifiedTipLedger
  state : MultichainState

local instance (h : Head) : Decidable (Fits h) := by unfold Fits; infer_instance

/-- The caller supplies actual verified cryptographic observations and a
pinned local escrow. This checks their agreement at each representation. -/
def run (k : Clock) (w : Witness) : Option Result := do
  let out ← Program.publish k w.prior w.expected w.update
  let t ← Funded.decodePaid w.payment
  guard (out = encode true t.head ∧ Fits t.head ∧ t.chains.Nodup)
  let receipt ← Receipt.verify (projection t.head).2 w.bundle
  guard (receipt.checkpoint = t.head.block ∧ receipt.observation = t.observed ∧
         receipt.legacy = Funded.part w.payment 212 852 ∧
         Receipt.record receipt = w.payment.drop 2222 ∧
         t.solverBefore = 0 ∧ t.solverAfter = t.observed.sell ∧
         t.escrowBefore = t.escrowAfter + t.observed.sell)
  let (ledger,state) ← Funded.execute t
  guard (Funded.compare t ledger state)
  return ⟨t,receipt,ledger,state⟩

def FromReceipt (w : Witness) (r : Result) : Prop :=
  let t := r.reader
  r.receipt.checkpoint = t.head.block ∧ r.receipt.observation = t.observed ∧
  Receipt.record r.receipt = w.payment.drop 2222 ∧
  ∃ c e, Receipt.Anchored (projection t.head).2 w.bundle c ∧
    Receipt.Proven c.block e ∧ Receipt.Delivered c e r.receipt

def Irrevocable (r : Result) : Prop :=
  ∀ tail, let t := r.reader
    let s := runInterchainTrace t.chains r.state tail
    MultichainInvariant t.chains s ∧
    (∀ replacement, stepInterchain t.chains s
      (.settleOriginViaSpine t.observed.intent replacement) = none) ∧
    stepInterchain t.chains s (.reclaimExpiredOrigin t.observed.intent) = none

def FundedEffect (r : Result) : Prop :=
  let t := r.reader
  t.solverAfter = t.solverBefore + t.observed.sell ∧
  t.escrowBefore = t.escrowAfter + t.observed.sell ∧
  ∃ staged, Funded.prepare t = some staged ∧
    Settlement.Effects t.rules t.chains t.observed.spine t.observed.intent
      t.claim t.fields t.initial staged r.ledger r.state


variable {w : Witness} {r : Result} {a : Head} {f : Bool} {p : Fulu.Profile}
  {consensus : Fork.Consensus} {registry : Fork.Registry consensus}

/-- User-visible safety follows under explicit registration, attribution,
SSZ interpretation and signature/branch fidelity hypotheses. No escrow or
post-state premise asserts that the requested payment already succeeded. -/
theorem sound_given_attribution (prior : decode w.prior = some (f,a))
    (link : Program.Linked (Fulu.authority p) a w.update)
    (trust : Fulu.Attribution registry p) (projectionOK : Fulu.Projection registry p)
    (enrolled : Fork.Enrolled registry a)
    (success : run p.clock w = some r) :
    Step (Fulu.authority p) a r.reader.head ∧ Fork.Enrolled registry r.reader.head ∧
    FromReceipt w r ∧ FundedEffect r ∧ Irrevocable r := by
  have guard_ok : ∀ (q : Prop) [Decidable q] (u : Unit), (guard q : Option Unit) = some u ↔ q := by
    intro q inst u
    cases u
    by_cases h : q <;> simp [guard, h]
  simp only [run, Option.bind_eq_bind, Option.bind_eq_some_iff,
    guard_ok, Option.pure_def, Option.some.injEq, exists_const] at success
  obtain ⟨out, pub, t, settled, first, v, valid, same, ⟨l,s⟩, executed, _, result⟩ := success
  cases result
  obtain ⟨wrote,fit,distinct⟩ := first
  obtain ⟨step,_,matchOut,_⟩ := Program.publish_sound prior link pub
  have decoded := decode_encode true fit
  rw [← wrote, matchOut] at decoded
  have equality : a.install w.update.route.last = t.head := by
    obtain ⟨_,_,vote,read,ev,fit',_,_⟩ := commit_exact.mp
      (show commit w.prior w.expected (Program.evaluate p.clock a w.update) = some out by
        simpa only [Program.publish, prior, Option.bind_eq_bind, Option.bind_some] using pub)
    rw [prior] at read
    cases read
    have eq := (Program.accepted link ev).1
    subst vote
    rw [decode_encode true fit'] at decoded
    exact (Prod.mk.inj (Option.some.inj decoded)).2
  rw [equality] at step
  obtain ⟨block, obs, _, record, zero, cash, reserve⟩ := same
  obtain ⟨stage, prep, effects, future⟩ := Funded.execution_sound step distinct executed
  exact ⟨step, Fork.step_enrolled (Fulu.checks trust projectionOK) enrolled step,
    ⟨block,obs,record,(Receipt.verify_sound valid).2⟩,
    ⟨by simpa only [zero,Nat.zero_add] using cash, reserve,stage,prep,effects⟩,future⟩

/-- Recheck the observation bits against the profile at the actual prior
account before running the payment. The prior is read from the witness,
not a caller-supplied head for checking the committee. -/
def runChecked (p : Fulu.Profile) (w : Witness) : Option Result := do
  let (_, prior) ← decode w.prior
  if Program.checkInput p prior w.update then run p.clock w else none

theorem checked_payment (prior : decode w.prior = some (f,a))
    (trust : Fulu.Attribution registry p) (projectionOK : Fulu.Projection registry p)
    (enrolled : Fork.Enrolled registry a)
    (success : runChecked p w = some r) :
    Step (Fulu.authority p) a r.reader.head ∧ Fork.Enrolled registry r.reader.head ∧
    FromReceipt w r ∧ FundedEffect r ∧ Irrevocable r := by
  simp only [runChecked, prior, Option.bind_eq_bind, Option.bind_some] at success
  split at success
  · next checked =>
    exact sound_given_attribution prior (Program.linked_of_check checked) trust projectionOK enrolled success
  · contradiction

#assert_std_axioms checked_payment

end Dreggference.Finality.Linked

#assert_std_axioms Dreggference.Finality.Linked.sound_given_attribution
