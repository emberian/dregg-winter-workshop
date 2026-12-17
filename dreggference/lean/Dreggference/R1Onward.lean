-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.R1Circulation

/-!
Repeated private purchases on the ordered D12 ledger. Each recipient
spends only the note just earned, the first output of the previous
purchase. Separate authorization and proof admission are required at
every step. `route_balance` counts exactly the residual purchasing power
along a route of any length, on `D12Ledger.State` stepped by
`D12Ledger.step`, the ledger whose admission the Rust links. It neither
assumes a public exit nor gives a supplier discretion over upstream
change. `onward64_hop` shows that the machine-word function the wallet
links, D12Room.onward64, admits exactly the capped purchases a route
takes and returns their change.
-/
namespace Dreggference.R1Circulation
open D12Ledger D12Room
set_option autoImplicit false

/-- One onward purchase: what is paid, the agent's cap, and the dummy
nullifier and new positions (commitment, nullifier) of its outputs. -/
structure InvoiceHop where
  amount : Nat
  cap : Nat
  dummy : Nat
  supplier : Nat × Nat
  change : Nat × Nat
  pad : Nat × Nat

/-- The note the supplier receives from a hop paid out of `n`. -/
def received (n : Note) (p : InvoiceHop) : Note :=
  ⟨p.supplier.1, n.asset, p.amount, p.supplier.2⟩

/-- A step pays from the current note, within the payer's cap, and the
supplier's new note pays the next step. -/
inductive Route : State → Note → List InvoiceHop → State → Note → Prop
  | stop (s : State) (n : Note) : Route s n [] s n
  | next {s mid final : State} {n last : Note} {steps : List InvoiceHop}
      (p : InvoiceHop) (price : Payable n.amount p.amount) (allowed : p.amount ≤ p.cap)
      (paid : step s (purchase n p.amount p.dummy p.supplier p.change p.pad none) = .ok mid)
      (more : Route mid (received n p) steps final last) :
      Route s n (p :: steps) final last

def remaining (value : Nat) : List InvoiceHop → Nat
  | [] => value
  | p :: ps => remaining p.amount ps

def change (value : Nat) : List InvoiceHop → List Nat
  | [] => []
  | p :: ps => (value - p.amount) :: change p.amount ps

/-- Along any route from a note of the ledger: every vault stays at or
above what unspent notes claim and does not move, each hop appends three
positions and burns two nullifiers, the last note is a position worth the
residual, and the changes left behind plus the residual are the value the
route started with. -/
theorem route_balance {s t : State} {first last : Note} {steps : List InvoiceHop}
    (backed : Backed s) (start : first ∈ s.leaves) (path : Route s first steps t last) :
    Backed t ∧ t.vault = s.vault ∧
    t.leaves.length = s.leaves.length + spendLeaves * steps.length ∧
    t.spent.length = s.spent.length + spendMarkers * steps.length ∧
    last ∈ t.leaves ∧ last.asset = first.asset ∧
    last.amount = remaining first.amount steps ∧
    (change first.amount steps).sum + remaining first.amount steps = first.amount := by
  unfold spendLeaves spendMarkers
  induction path with
  | stop => exact ⟨backed, rfl, by simp, by simp, start, rfl, rfl, by simp [change, remaining]⟩
  | @next a mid final n last steps p price allowed paid more ih =>
    have midBacked := step_backed backed (purchase_proved start (Nat.le_of_lt price.2)) paid
    obtain ⟨_, e, _, hmid, _⟩ := spend_ok paid
    simp only [D12Ledger.held, Option.some.injEq] at e
    have got : received n p ∈ mid.leaves := by
      rw [hmid]; simp [received, outputs]
    obtain ⟨b, v, l, sp, held, asset, value, sum⟩ := ih midBacked got
    have pa := price.1
    have pb := price.2
    refine ⟨b, ?_, ?_, ?_, held, by rw [asset]; rfl, value, ?_⟩
    · rw [v, hmid]
      funext x
      simp [debited]
    · rw [l, hmid]
      simp [outputs]
      omega
    · rw [sp, hmid]
      simp
      omega
    · simp only [change, remaining, List.sum_cons]
      simp only [received] at sum
      omega

/-- What the wallet links decides each hop. D12Room.onward64 is nonzero
on a note's balance, an amount and a 24-bit cap exactly when a route can
take that hop, and its value is the change the hop appends. -/
theorem onward64_hop {n : Note} {p : InvoiceHop} {balance amount cap : UInt64}
    (b : balance.toNat = n.amount) (a : amount.toNat = p.amount) (c : cap.toNat = p.cap) :
    (onward64 balance amount cap ≠ 0 ↔
      Payable n.amount p.amount ∧ p.amount ≤ p.cap ∧ p.cap < 16777216) ∧
    (onward64 balance amount cap ≠ 0 →
      (onward64 balance amount cap).toNat = n.amount - p.amount) := by
  refine ⟨by rw [onward64_iff, Admitted, b, a, c], fun ok => ?_⟩
  have sum := split64_sum (onward64_eq ok ▸ ok)
  rw [onward64_eq ok]
  omega

#assert_std_axioms route_balance onward64_hop
#assert_std_axioms D12Room.room64_iff D12Room.consume_ticket D12Room.cash_or_private
#assert_std_axioms D12Room.split64_iff D12Room.split64_sum D12Room.onward64_iff D12Room.onward64_eq
#assert_std_axioms D12Room.step64_eq D12Room.auction64_eq D12Room.reserved64_eq
  D12Room.auctionCode_eq_zero D12Ledger.auction_ok D12Room.creditCode_eq_zero
  D12Room.debitCode_eq_zero
#assert_std_axioms D12Ledger.step_ok D12Ledger.burns_distinct D12Ledger.burned_once
  D12Ledger.collected_once D12Ledger.step_backed D12Ledger.run_backed D12Ledger.solvent
  D12Ledger.step_vault D12Ledger.release_once D12Ledger.step_exact D12Ledger.conserved
end Dreggference.R1Circulation
