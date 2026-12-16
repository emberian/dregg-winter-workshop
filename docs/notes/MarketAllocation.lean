/-!
Run `lean +v4.37.0-rc2 -j2 docs/notes/MarketAllocation.lean`.

Accounting model of provider_market.rs (check_budget), provider_market/pricing.rs
(Budget::estimate_wire), and the two one-slot queues in examples/shared_service.rs.
All values are natural numbers in one asset. Project *successful checked* SDK
arithmetic, eligible offers and independently authenticated operator pins here.
The caller pairs a request with its authenticated buyer limits and fee assumptions.
Lease capacity, deadline feasibility and offer authorization are separate gates.
The two Bool values name the two distinct operators. Split leases belong to one
request, run sequentially and occupy both operators. Concurrent requests require
distinct IDs. Caps are per funded request. Two approvals from the same wallet
still require the controller to reserve distinct funds.

This does not prove Rust refinement, identity authentication, scheduling optimality,
receipt validity, persistence or eventual refund. Used ticks represent an authorized
prefix. Unused reserve is the amount due back after settlement. Expenses are buyer
allowances outside the PayWord channel. Switch preferences are ranking inputs only.
-/
namespace MarketAllocation

structure Lease where
  ticks : Nat
  price : Nat

structure Buyer where
  ticks : Nat
  maxPrice : Nat
  cap : Nat
  totalCap : Nat
  fixed : Nat
  bytesPerTick : Nat
  perMiB : Nat

structure Award where
  request : Nat
  first : Bool
  head : Lease
  tail : Option Lease := none

def reserve (l : Lease) := l.ticks * l.price
def paid (l : Lease) (k : Nat) := k * l.price
def refund (l : Lease) (k : Nat) := (l.ticks - k) * l.price

theorem lease_conservation (l : Lease) {k : Nat} (h : k ≤ l.ticks) :
    paid l k + refund l k = reserve l := by
  unfold paid refund reserve
  rw [← Nat.add_mul, Nat.add_sub_of_le h]

-- Keep the million-unit constant on the left. Nat.add recurses on its
-- right operand, and explicit normalization here otherwise gets expensive.
def charge (n : Nat) := (1048575 + n) / 1048576
def traffic (b : Buyer) (l : Lease) := charge (l.ticks * b.bytesPerTick * b.perMiB)

-- Rounding separately can add one quote unit even before the second setup.
theorem rounding (x y : Nat) :
    charge (x + y) ≤ charge x + charge y ∧
    charge x + charge y ≤ charge (x + y) + 1 := by
  unfold charge
  omega

def Award.sum (a : Award) (f : Lease → Nat) : Nat :=
  f a.head + (a.tail.map f).getD 0

def expenses (b : Buyer) (a : Award) := a.sum (fun l => b.fixed + traffic b l)
def total (b : Buyer) (a : Award) := a.sum reserve + expenses b a

-- Complete lot only. Market::award itself may also return a partial fill.
def approved (b : Buyer) (a : Award) : Bool :=
  let within := fun (l : Lease) =>
    decide (0 < l.ticks ∧ l.ticks ≤ 16 ∧ 0 < l.price ∧ l.price ≤ b.maxPrice)
  decide (0 < b.bytesPerTick) && within a.head && (a.tail.map within).getD true &&
    decide (a.sum Lease.ticks = b.ticks ∧ a.sum reserve ≤ b.cap ∧ total b a ≤ b.totalCap)

def accounted (a : Award) (k j : Nat) (f : Lease → Nat → Nat) : Nat :=
  f a.head k + (a.tail.map (fun l => f l j)).getD 0

theorem settlement (a : Award) (b : Buyer) (k j : Nat)
    (ok : approved b a = true) (hk : k ≤ a.head.ticks)
    (hj : j ≤ (a.tail.map Lease.ticks).getD 0) :
    let p := accounted a k j paid
    let r := accounted a k j refund
    p + r = a.sum reserve ∧ p + r ≤ b.cap ∧
    p + expenses b a ≤ b.totalCap ∧
    b.totalCap - total b a + r + p + expenses b a = b.totalCap := by
  simp only [approved, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨_, _, cap, ceiling⟩ := ok
  have balance : accounted a k j paid + accounted a k j refund = a.sum reserve := by
    have first := lease_conservation a.head hk
    cases ht : a.tail with
    | none => simpa [accounted, Award.sum, ht] using first
    | some l =>
      simp [ht] at hj
      have second := lease_conservation l hj
      simp [accounted, Award.sum, ht]
      omega
  unfold total at ceiling ⊢
  dsimp
  omega

-- A recovered auction balance is separate from the buyer's approval ceiling.
-- Change bypasses the channel. A payer can count a refund only once it settles.
theorem recovered_balance (a : Award) (b : Buyer) (funds k j : Nat)
    (ok : approved b a = true) (hk : k ≤ a.head.ticks)
    (hj : j ≤ (a.tail.map Lease.ticks).getD 0) (funded : a.sum reserve ≤ funds) :
    funds - a.sum reserve + accounted a k j refund = funds - accounted a k j paid := by
  have balance := (settlement a b k j ok hk hj).1
  omega

def uses (a : Award) (op : Bool) := a.first == op || a.tail.isSome

def concurrent (a b : Award) : Bool :=
  a.request != b.request && a.first != b.first && a.tail.isNone && b.tail.isNone

-- Characterization for two operators, including the converse. Distinct
-- request IDs alone do not free the other slot for a split request.
theorem concurrent_iff (a b : Award) :
    concurrent a b = true ↔
      a.request ≠ b.request ∧ ∀ op, uses a op = true → uses b op = false := by
  cases ha : a.first <;> cases hb : b.first <;>
    cases ht : a.tail <;> cases hu : b.tail <;>
    simp [concurrent, uses, ha, hb, ht, hu, Bool.forall_bool]

-- Expense headroom belongs to each request individually. An aggregate
-- budget check alone can spend another buyer's spare allowance.
def admitBoth (a b : Award) (x y : Buyer) : Bool :=
  concurrent a b && approved x a && approved y b

theorem admitBoth_sound (a b : Award) (x y : Buyer) (h : admitBoth a b x y = true) :
    a.request ≠ b.request ∧ (∀ op, uses a op = true → uses b op = false) ∧
    total x a ≤ x.totalCap ∧ total y b ≤ y.totalCap ∧
    total x a + total y b ≤ x.totalCap + y.totalCap := by
  simp only [admitBoth, Bool.and_eq_true, approved, decide_eq_true_eq] at h
  obtain ⟨⟨slots, _, _, _, left⟩, _, _, _, right⟩ := h
  obtain ⟨ids, disjoint⟩ := (concurrent_iff a b).mp slots
  exact ⟨ids, disjoint, left, right, Nat.add_le_add left right⟩

-- At equal pass count, compare buyer cost before any private switch penalty.
theorem split_cheaper (b : Buyer) (id : Nat) (op : Bool) (x y z : Lease) :
    total b ⟨id, op, x, some y⟩ < total b ⟨id, op, z, none⟩ ↔
    reserve x + reserve y + b.fixed + traffic b x + traffic b y <
      reserve z + traffic b z := by
  simp [total, expenses, Award.sum]
  omega


-- Every split pays a second fixed fee and at most one extra rounding unit.
theorem split_expenses (b : Buyer) (id : Nat) (op : Bool) (x y z : Lease)
    (same : z.ticks = x.ticks + y.ticks) :
    let one := expenses b ⟨id, op, z, none⟩ + b.fixed
    let two := expenses b ⟨id, op, x, some y⟩
    one ≤ two ∧ two ≤ one + 1 := by
  have h := rounding (x.ticks * b.bytesPerTick * b.perMiB) (y.ticks * b.bytesPerTick * b.perMiB)
  simp [expenses, Award.sum, traffic, same, Nat.add_mul]
  omega

namespace Controls

-- Pricing fixture setup_and_bandwidth_change_which_complete_lot_fits.
def buyer : Buyer := ⟨4, 10, 100, 100, 2, 524288, 1⟩
def split : Award := ⟨1, false, ⟨2, 1⟩, some ⟨2, 1⟩⟩
def solo : Award := ⟨1, true, ⟨4, 2⟩, none⟩

example : split.sum reserve = 4 ∧ expenses buyer split = 6 ∧ total buyer split = 10 ∧
    total buyer solo = 12 := by decide
example : total {buyer with fixed := 5} solo = 15 ∧
    total {buyer with fixed := 5} split = 16 := by decide
example : approved {buyer with cap := 4, totalCap := 10} split = true ∧
    approved {buyer with cap := 3} split = false ∧
    approved {buyer with totalCap := 9} split = false ∧
    approved {buyer with ticks := 5} split = false := by decide
example : charge 0 = 0 ∧ charge 1048576 = 1 ∧ charge 1048577 = 2 ∧
    charge 524288 + charge 524288 = 2 := by decide
example : approved {buyer with ticks := 16} ⟨1, false, ⟨16, 1⟩, none⟩ = true ∧
    approved {buyer with ticks := 17} ⟨1, false, ⟨17, 1⟩, none⟩ = false := by decide

-- shared_service B and C each saturate their own all-in allowance.
def shared (n cap : Nat) : Buyer := ⟨n, cap, cap, cap, 1, 1048576, 1⟩
def primary : Award := ⟨12, false, ⟨3, 2⟩, none⟩
def backup : Award := ⟨13, true, ⟨2, 3⟩, none⟩

example : approved (shared 3 10) primary = true ∧ total (shared 3 10) primary = 10 ∧
    approved (shared 2 9) backup = true ∧ total (shared 2 9) backup = 9 ∧
    concurrent primary backup = true := by decide
example : concurrent primary {backup with request := 12} = false ∧
    concurrent primary {backup with first := false} = false ∧
    concurrent split backup = false ∧ concurrent primary split = false := by decide
-- Moving one unit of approval from B to C preserves the aggregate, yet B fails.
example : admitBoth primary backup (shared 3 10) (shared 2 9) = true ∧
    total (shared 3 9) primary + total (shared 2 10) backup = 9 + 10 ∧
    admitBoth primary backup (shared 3 9) (shared 2 10) = false := by decide

-- D fits without collection slack. Finish must precede the exclusive deadline.
def fits (ready rate ticks margin deadline : Nat) : Bool :=
  decide (max (500 + 7) ready + rate * ticks + margin < deadline)
example : fits 510 5 2 0 523 = true ∧ fits 510 5 2 8 523 = false ∧
    fits 510 5 2 8 528 = false ∧ fits 510 5 2 8 529 = true := by decide
-- E's raw reserve fits but delivery does not.
example : approved (shared 2 6) ⟨15, false, ⟨2, 2⟩, none⟩ = false ∧
    approved {shared 2 6 with fixed := 0, perMiB := 0} ⟨15, false, ⟨2, 2⟩, none⟩ = true := by decide

-- Local paid service bill, two five-tick leases, two redeemed ticks each.
def bill : Award := ⟨1, false, ⟨5, 2⟩, some ⟨5, 2⟩⟩
example : bill.sum reserve = 20 ∧ accounted bill 2 2 paid = 8 ∧
    accounted bill 2 2 refund = 12 ∧ 140 - bill.sum reserve + accounted bill 2 2 refund = 132 ∧
    accounted bill 0 0 refund = 20 ∧ accounted bill 5 5 refund = 0 := by decide

end Controls
end MarketAllocation
