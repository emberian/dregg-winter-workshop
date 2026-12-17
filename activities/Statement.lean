import ChargedLease

/-!
A public reader of InferenceLease.collect needs a pinned transaction and
a current observation of the channel. Collection closes the lease, while
refund can still change what is owed to the payer. These are the amounts
of the transfers, before gas costs.

Rust authenticates the expected contract, raw worker call, successful
receipt, Collected event and channel on one canonical branch. The holding
of a private grant, an inference result or the operator journal is absent
from this decision. A read does not authorize a new payment.
-/
namespace Statement
set_option autoImplicit false

structure Claim where
  tick : Nat
  price : Nat

structure Facts where
  cap : Nat
  closed : Bool
  paid : Nat
  refunded : Bool
  unitPrice : Nat
  eventTick : Nat
  eventWei : Nat

structure Amounts where
  worker : Nat
  deposit : Nat
  returned : Nat
  due : Nat
  deriving DecidableEq, Repr

def Exact (c : Claim) (f : Facts) : Prop :=
  0 < c.tick ∧ c.tick ≤ f.cap ∧ 0 < c.price ∧ f.unitPrice = c.price ∧
  f.closed = true ∧ f.paid = c.tick ∧ f.eventTick = c.tick ∧
  f.eventWei = c.tick * c.price ∧ (f.refunded = true → c.tick < f.cap)

instance (c : Claim) (f : Facts) : Decidable (Exact c f) := by unfold Exact; infer_instance

def amounts (c : Claim) (f : Facts) : Amounts :=
  let rest := (f.cap - c.tick) * c.price
  ⟨c.tick * c.price, f.cap * c.price, if f.refunded then rest else 0,
    if f.refunded then 0 else rest⟩

def read (c : Claim) (f : Facts) : Option Amounts :=
  if Exact c f then some (amounts c f) else none

variable {c : Claim} {f : Facts} {a : Amounts}

theorem read_iff : read c f = some a ↔ Exact c f ∧ a = amounts c f := by
  unfold read
  split <;> simp_all [eq_comm]

theorem conserves (ok : read c f = some a) :
    a.worker = f.eventWei ∧ a.deposit = f.cap * f.unitPrice ∧
    a.worker + a.returned + a.due = a.deposit := by
  obtain ⟨⟨_, cap, _, price, _, _, _, amount, _⟩, rfl⟩ := read_iff.mp ok
  have eq : c.tick * c.price + (f.cap - c.tick) * c.price = f.cap * c.price := by
    rw [← Nat.add_mul, Nat.add_sub_of_le cap]
  cases h : f.refunded <;> simp [amounts, h, price, amount, eq]

/-- The single other successful transition available after a partial
collection moves exactly the outstanding amount to the payer. -/
theorem refund (ok : read c f = some a) (openRefund : f.refunded = false)
    (partialClaim : c.tick < f.cap) :
    0 < a.due ∧ a.returned = 0 ∧
    read c {f with refunded := true} = some {a with returned := a.due, due := 0} := by
  obtain ⟨exactClaim, rfl⟩ := read_iff.mp ok
  obtain ⟨t, cap, pos, price, closed, paid, tick, amount, _⟩ := exactClaim
  refine ⟨?_, ?_, read_iff.mpr ⟨⟨t, cap, pos, price, closed, paid, tick, amount,
    fun _ => partialClaim⟩, ?_⟩⟩
  · simpa [amounts, openRefund] using Nat.mul_pos (Nat.sub_pos_of_lt partialClaim) pos
  · simp [amounts, openRefund]
  · simp [amounts, openRefund]

/-- Without a fresh observation the same successful claim receipt is
compatible with two different outstanding balances. -/
theorem receipt_alone_insufficient (ok : read c f = some a)
    (openRefund : f.refunded = false) (partialClaim : c.tick < f.cap)
    (predict : Claim → Nat → Nat → Nat → Nat) :
    ¬ ∀ (g : Facts) (b : Amounts), read c g = some b →
      predict c g.cap g.eventTick g.eventWei = b.due := by
  intro correct
  obtain ⟨pos, _, after⟩ := refund ok openRefund partialClaim
  have before := correct f a ok
  have later := correct _ _ after
  exact Nat.ne_of_gt pos (before.symm.trans later)

/-- A closed high tick seen by this reader agrees with the conditional
decision on the worker side whenever the worker has the matching credit,
chosen answer, and valid proof for this offer. -/
theorem higher_receipt {m : Conditional.Offer} {v : Conditional.View} {p : Conditional.Answer}
    (ok : read c f = some a) (valid : Conditional.Shape m) (fit : Conditional.Fits m p)
    (quote : m.tick = c.tick) (seen : v.paid = some f.paid) (credit : v.credit = c.tick) :
    Conditional.next m v (some (.fulfilled p.result)) (some p) = .receipt := by
  have paid := (read_iff.mp ok).1.2.2.2.2.2.1
  simp [Conditional.next, valid, fit, Conditional.fulfilled, seen, credit, paid, quote]

/-- The worker can use the same public statement after a lapse, including
after a refund or total loss of deputy custody. -/
theorem prior_receipt {m : Conditional.Offer} {v : Conditional.View}
    (ok : read c f = some a) (valid : Conditional.Shape m)
    (quote : c.tick + 1 = m.tick) (seen : v.paid = some f.paid) (credit : v.credit = c.tick) :
    Conditional.next m v (some .lapsed) none = .priorReceipt := by
  obtain ⟨⟨pos, _, _, _, _, paid, _⟩, _⟩ := read_iff.mp ok
  simp [Conditional.next, valid, seen, credit, pos, quote, paid]

/-! ## Reconciliation by a returning owner

The public receipt alone does not establish who exercised a private grant.
The owner also needs the quoted tick and an authenticated link between the
selected transaction and this particular charged history.
-/

/-- The projection uses no private answer, checker, or decryption key.
A payment below the quoted tick discharged the earlier voucher only. -/
def debits (quoted paid : Nat) : List Nat :=
  if paid = quoted then [paid] else []

open ChargedLease

/-- Given an actual settled transaction in an ordered execution, recover
the entire local debit list. For a fulfillment, its value at the agreed
unit price equals the public transfer. The lapse case has a positive
public transfer but no charge to the newly suspended call. -/
theorem reconcile {m : Conditional.Offer} {q : Quote} {s t : Head}
    {fees : List Nat} {payments : List Payment} {tx : String}
    (ok : read c f = some a)
    (h : History m q s fees payments t) (fresh : s.stage = .suspended)
    (unpaid : s.paid = none) (canonical : (f.paid, tx) ∈ payments) :
    fees = debits m.tick c.tick ∧ payments = [(c.tick, tx)] ∧
    t.paid = some (c.tick, tx) ∧
    ((c.tick = m.tick ∧ fees = [q.debit] ∧ a.worker = q.debit * c.price ∧
      t.stage = .charged ∧ ∃ reply, Conditional.Fits m reply ∧
        t.chosen = some (.fulfilled reply.result) ∧ Bound m q t.row (some reply.result)) ∨
     (c.tick + 1 = m.tick ∧ fees = [] ∧ 0 < a.worker ∧ t.chosen = some .lapsed)) := by
  obtain ⟨⟨positive, _, unitPrice, _, _, paid, _⟩, rfl⟩ := read_iff.mp ok
  rw [paid] at canonical
  by_cases hi : c.tick = m.tick
  · rw [hi] at canonical
    obtain ⟨one, single, closed, charged, reply, fit, chosen, binding⟩ :=
      high_payment h fresh unpaid canonical
    have booked : q.debit = m.tick := binding.2.2.2.2.2
    exact ⟨by simp [debits, hi, one], by rw [hi]; exact single, by rw [hi]; exact closed,
      .inl ⟨hi, by rw [booked]; exact one, by simp [amounts, hi, booked], charged,
        reply, fit, chosen, binding⟩⟩
  · obtain ⟨emptyFees, single, closed, lapse, _, prior⟩ :=
      low_payment h fresh unpaid canonical hi
    exact ⟨by simp [debits, hi, emptyFees], single, closed,
      .inr ⟨prior, emptyFees, Nat.mul_pos positive unitPrice, lapse⟩⟩

private def flag : String → Option Bool
  | "0" => some false
  | "1" => some true
  | _ => none

def command (args : List String) : Option String := do
  let [tick, price, cap, closed, paid, refunded, unitPrice, eventTick, eventWei] := args
    | none
  let c : Claim := ⟨← tick.toNat?, ← price.toNat?⟩
  let f : Facts := ⟨← cap.toNat?, ← flag closed, ← paid.toNat?, ← flag refunded,
    ← unitPrice.toNat?, ← eventTick.toNat?, ← eventWei.toNat?⟩
  match read c f with
  | none => return "refuse"
  | some a => return s!"{a.worker} {a.deposit} {a.returned} {a.due}"

end Statement
