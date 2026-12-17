import ChargedLease
import PanZk.Bushel.ChargedLease
import Statement

/-!
# Reading a charged Bushel purchase from a different process

An independently restored Bushel checkpoint supplies the row to the
executable lease decision. Only the checkpoint reader sees the full
form, grant, proofs, worker and checker signatures. The owner pins the
quote before dispatch. The returning payment reader additionally needs
an authenticated observation of the pinned transaction and its channel.
The statements below connect those three views without assuming that
an entry in a local meter caused any transfer.
-/
namespace ChargedProjection

open Conditional
open PanZk.Bushel.AgentContinuation.AuthorizedCharge
open PanZk.Bushel.AgentContinuation.ChargedLease

set_option autoImplicit false

variable {E K P : Type} [DecidableEq K]
  {H : Host E K P} {t : Ticket} {x : Attempt K P}
  {before : Slot String E} {a : Advance E} {result head : String}
  {m : Offer} {q : ChargedLease.Quote} {v : View}

/-- The four comparisons made across independently authenticated roots.
The external mandate covers the lease price and all funding terms.
Opening a second price at this form needs the collision exhibited by
`same_quote_or_collision`. -/
def Linked (H : Host E K P) (t : Ticket) (x : Attempt K P)
    (m : Offer) (q : ChargedLease.Quote) : Prop :=
  t.mandate = m.id ∧ t.request = m.request ∧ H.formDigest x.form = q.form ∧
  t.tick = q.debit ∧ q.debit = m.tick

/-- The parked row names the quoted charge. The charged row below uses
the actual debit accepted by the membrane. They need not share a head. -/
def parked (H : Host E K P) (t : Ticket) (x : Attempt K P) (archive pin : String) :
    ChargedLease.Projection :=
  (t.mandate, t.request, H.formDigest x.form, x.approval.debit, some archive, pin)

/-- Exactly what the projection retains. Neither an arbitrary quote
nor a different authenticated archive can supply a missing equality. -/
theorem bound_iff (ok : issue H t x before result head = some a) {r : String} :
    ChargedLease.Bound m q (project a.bill) (some r) ↔
    Linked H t x m q ∧ r = result := by
  obtain ⟨_, form, pin, ticket, id, amount, archive, installed, _⟩ := issued H t x ok
  unfold ChargedLease.Bound ChargedLease.checkpoint project Linked
  simp only [ticket, id, amount, archive, installed, Prod.mk.injEq, Option.some.injEq]
  unfold present at form pin
  grind

/-- This discharges the booking premise of `ChargedLease.lifecycle` for
the exact change in the Bushel meter, even with prior sibling spend. -/
theorem booking (ok : issue H t x before result head = some a)
    (matchOrder : Linked H t x m q) {old : String} (valid : present old) :
    ChargedLease.Bound m q (parked H t x result old) (some result) ∧
    a.slot.spent - before.spent = q.debit ∧
    ChargedLease.Booking m q (parked H t x result old) (project a.bill)
      (a.slot.spent - before.spent) := by
  obtain ⟨named, form, _, _, _, _, _, _, _, _, spent, _⟩ := issued H t x ok
  have after := (bound_iff ok).mpr ⟨matchOrder, rfl⟩
  obtain ⟨grant, req, id, tick, debit⟩ := matchOrder
  have quoted : ChargedLease.Bound m q (parked H t x result old) (some result) := by
    apply ChargedLease.bound_iff.mpr
    refine ⟨old, valid.1, valid.2, ?_, id ▸ form.1, id ▸ form.2, debit⟩
    simp [parked, grant, req, id, named.2.2.2.2.2, tick]
  have change : a.slot.spent - before.spent = q.debit := by rw [spent, Nat.add_sub_cancel_left, tick]
  exact ⟨quoted, change, change, result, quoted, after⟩

/-- For every fresh chain view, gating a real charged checkpoint is
equivalent to the original higher-claim decision, the cross-root link,
and the durable choice of this very archive. -/
theorem higher_iff (ok : issue H t x before result head = some a)
    {step : Next} (high : Higher step) {saved : Option Choice} {p : Option Answer} :
    ChargedLease.next m q .charged (project a.bill) v saved p = .lease step ↔
    Conditional.next m v saved p = step ∧ Linked H t x m q ∧
      saved = some (.fulfilled result) := by
  rw [ChargedLease.charged_iff high]
  constructor
  · rintro ⟨permitted, _, r, selected, bound⟩
    obtain ⟨link, rfl⟩ := (bound_iff ok).mp bound
    exact ⟨permitted, link, selected⟩
  · rintro ⟨permitted, link, selected⟩
    exact ⟨permitted, rfl, result, selected, (bound_iff ok).mpr ⟨link, rfl⟩⟩

/-- Account::bind sends the whole meter in the charged phase. The
fixture gives each order a fresh instance. Sharing an instance would
require retaining the prior meter or an authenticated difference. -/
def reader (a : Advance E) : ChargedLease.Projection :=
  (a.bill.ticket.mandate, a.bill.ticket.request, a.bill.form, a.slot.spent,
    some a.bill.result, a.bill.checkpoint)

theorem meter_iff (ok : issue H t x before result head = some a) :
    reader a = project a.bill ↔ before.spent = 0 := by
  obtain ⟨_, _, _, _, _, debit, _, _, _, _, meter, _⟩ := issued H t x ok
  simp [reader, project, meter, debit]

/-- Account::verify_receipt compares the full receipt digest independently
of the cell's projected output. This read joins the archive checker's
digest to the *same evidence* that advanced the authorized Bushel slot. -/
def restore (a : Advance E) (digest : String) : Option ChargedLease.Projection :=
  if digest = a.bill.bodyDigest then some (reader a) else none

theorem restored (ok : issue H t x before result head = some a)
    {digest : String} {row : ChargedLease.Projection} (checked : restore a digest = some row) :
    row = reader a ∧
    ∃ ev, before.parked (H.formDigest x.form) = some (x.grant, ev) ∧
      H.tags.delivery x.approval.delegate x.approval ev = true ∧
      H.archived x.approval.delegate x.approval ev result = true ∧
      H.verifies ev digest = true ∧ (H.receipt ev).digest = digest ∧
      (H.receipt ev).query = query t x.form.spec.query.queryRoot ∧
      (H.receipt ev).matrix + 1 = 24 * t.tick ∧ (H.receipt ev).fee = 0 := by
  obtain ⟨_, _, _, _, ev, found, signed, fits, attested, queryEq, _, valid, actual, _⟩ :=
    certified H t x ok
  unfold restore at checked
  split at checked
  · rename_i same
    obtain ⟨_, _, fee, _, index⟩ := fits
    exact ⟨(Option.some.inj checked).symm, ev, found, signed, attested, same ▸ valid,
      actual.symm.trans same.symm, queryEq, index.trans ((issued H t x ok).1.2.2.1), fee⟩
  · contradiction

/-- Use the checker-authenticated order and the debit to construct the
public reader's *expected* claim. The signed call, transaction identity,
contract, channel and branch must be checked externally. -/
def expected (bill : Bill) : Statement.Claim :=
  ⟨bill.debit, bill.ticket.priceWei⟩

variable {f : Statement.Facts} {balance : Statement.Amounts}

/-- An independently selected transaction under this ticket's channel.
The lookup returns authenticated event and channel fields on one canonical
branch. That is an explicit host obligation of eth::statement. -/
abbrev Bank := String → String → Option Statement.Facts

def readBank (bank : Bank) (bill : Bill) (tx : String) :
    Option (Statement.Facts × Statement.Amounts) := do
  let facts ← bank bill.ticket.channel tx
  let amounts ← Statement.read (expected bill) facts
  return (facts, amounts)

theorem readBank_iff {bank : Bank} {bill : Bill} {tx : String} :
    readBank bank bill tx = some (f, balance) ↔
    bank bill.ticket.channel tx = some f ∧ Statement.read (expected bill) f = some balance := by
  simp [readBank, Option.bind_eq_some_iff]

theorem accounting (ok : issue H t x before result head = some a)
    (confirmed : Statement.read (expected a.bill) f = some balance) :
    f.paid = t.tick ∧ f.unitPrice = t.priceWei ∧
    balance.worker = f.eventWei ∧
    balance.worker = t.priceWei * (a.slot.spent - before.spent) ∧
    balance.worker + balance.returned + balance.due = balance.deposit ∧
    balance.deposit = f.cap * t.priceWei := by
  obtain ⟨_, _, _, ticket, _, amount, _⟩ := issued H t x ok
  obtain ⟨_, _, _, unit, _, paid, _, value, _⟩ := (Statement.read_iff.mp confirmed).1
  obtain ⟨transfer, deposit, conserved⟩ := Statement.conserves confirmed
  have price : f.unitPrice = t.priceWei := by simpa [expected, ticket] using unit
  have actual : f.eventWei = (claim a.bill).wei := by
    simpa [claim, expected, Nat.mul_comm] using value
  exact ⟨paid.trans amount, price, transfer, transfer.trans (actual.trans (cost H t x ok).2.1),
    conserved, price ▸ deposit⟩

def start (row : ChargedLease.Projection) (v : View) : ChargedLease.Head :=
  ⟨.suspended, row, none, v.credit, none⟩

def finish (m : Offer) (a : Advance E) (tx : String) : ChargedLease.Head :=
  ⟨.charged, reader a, some (.fulfilled a.bill.result), m.tick, some (m.tick, tx)⟩

variable {p : Answer} {suspended : ChargedLease.Projection}

/-- An accepted selection, the computed Bushel transition and continued
funding suffice to construct the ordered history through collection.
The last transition uses the bank's receipt for the chosen transaction.
The bank authentication of the receipt and the per-step journal commits
are host premises. No future receipt is needed to construct the charge. -/
theorem purchase (ok : issue H t x before p.result head = some a)
    (zero : before.spent = 0) (link : Linked H t x m q)
    {old : String} (parkPin : present old)
    (selected : ChargedLease.next m q .suspended suspended v none (some p) =
      .lease (.commit (.fulfilled p.result)))
    (fresh : View) (funded : fresh.paid = none) (same : fresh.credit = v.credit)
    (live : fresh.now < m.expiry) {bank : Bank} {tx : String}
    {Wire : Type} (wire : Wire) (valid : Nat → Wire → Prop) (authentic : valid m.tick wire)
    (disk : Delivery.Disk Wire) (diskPin : disk.credit = fresh.credit)
    (confirmed : readBank bank a.bill tx = some (f, balance)) :
    bank t.channel tx = some f ∧
    balance.worker = t.priceWei * a.slot.spent ∧
    balance.worker + balance.returned + balance.due = balance.deposit ∧
    inspect H.toReader head (retain t x before p.result a) = some a.bill ∧
    (∃ log, Activity.Executes
      (Delivery.host ⟨m.expiry, m.cap, valid⟩ ⟨m.tick, wire, p.seq, fresh.now⟩)
      (Activity.compile Delivery.deliver).rows (Activity.compile Delivery.deliver).entry
      disk log (.completed true) ⟨m.tick, some (m.tick, wire)⟩) ∧
    ChargedLease.next m q .ack suspended v none none = .ack ∧
    ChargedLease.History m q (start suspended v) [a.slot.spent] [(f.paid, tx)]
      (finish m a tx) ∧
    ∀ late, (finish m a tx).ask m q late (some p) = .lease .receipt := by
  obtain ⟨parkedBound, amount, recorded⟩ := booking ok link parkPin
  rw [zero, Nat.sub_zero] at amount recorded
  rw [amount] at recorded
  obtain ⟨_, _, _, ticket, _, _, answer, _⟩ := issued H t x ok
  obtain ⟨_, _, _, price, tick⟩ := link
  obtain ⟨onBranch, statement⟩ := readBank_iff.mp confirmed
  obtain ⟨paidAt, _, _, total, conserved, _⟩ := accounting ok statement
  have paid : f.paid = m.tick := paidAt.trans (price.trans tick)
  rw [zero, Nat.sub_zero] at total
  have readHead := (meter_iff ok).mpr zero
  have progress := ChargedLease.lifecycle selected parkedBound recorded fresh
  obtain ⟨ack, past, collect, ran⟩ := ChargedLease.collectable selected parkedBound
    recorded fresh funded same live wire valid authentic disk diskPin
  refine ⟨ticket ▸ onBranch, total, conserved,
    (inspect_iff H t x ok).mpr zero, ran, ack, ?_, ?_⟩
  · let delivered : ChargedLease.Head :=
      ⟨.charged, project a.bill, some (.fulfilled p.result), m.tick, none⟩
    have settle : ChargedLease.Move m q delivered [] [(m.tick, tx)] (finish m a tx) := by
      unfold finish
      rw [readHead, answer]
      exact .collect tx (.inl collect)
    rw [amount, paid]
    exact past.append settle
  · intro late
    simp only [finish, ChargedLease.Head.ask, ChargedLease.Head.view, answer, readHead]
    exact (progress late funded same live).2.2.2.2.2

#assert_std_axioms bound_iff booking higher_iff meter_iff restored readBank_iff accounting purchase

end ChargedProjection
