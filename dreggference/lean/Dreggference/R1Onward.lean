-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.R1Circulation

/-!
Repeated private purchases on the list ledger of R1Circulation. Each
recipient spends only the note just earned at the first newly appended
position. Separate authorization and proof admission are required at
every step. `route_balance` counts exactly the residual purchasing power
along a route of any length. It neither assumes a public exit nor gives a
supplier discretion over upstream change.

`Route` and `route_balance` are statements about that Lean model. They
do not mention ChainShieldedPool, and a refinement from its commitments,
nullifiers, frames and tickets to this ledger is not proved anywhere.
The Rust is bound at one point: `onward64_purchase` and
`purchase_of_onward64` show that the machine-word function the wallet
links, D12Room.onward64, admits exactly the capped purchases this model
performs and returns their change.
-/
namespace Dreggference.R1Circulation
set_option autoImplicit false

variable {W : Type} (nf : Nat → Nat)

structure InvoiceHop where
  signer : Nat
  recipient : Nat
  amount : Nat
  cap : Nat
  dummy : Nat
  padding : Nat

/-- A step consumes the current payment, advances the position to
the first appended note and leaves the payer's change behind. -/
inductive Route : Ledger W → Nat → List InvoiceHop → Ledger W → Nat → Prop
  | stop (s : Ledger W) (index : Nat) : Route s index [] s index
  | next {s mid final : Ledger W} {index last : Nat} {steps : List InvoiceHop}
      (p : InvoiceHop) (allowed : p.amount ≤ p.cap)
      (paid : purchase nf s index p.signer p.recipient p.amount p.dummy p.padding = some mid)
      (more : Route mid s.leaves.length steps final last) :
      Route s index (p :: steps) final last

def remaining (value : Nat) : List InvoiceHop → Nat
  | [] => value
  | p :: ps => remaining p.amount ps

def change (value : Nat) : List InvoiceHop → List Nat
  | [] => []
  | p :: ps => (value - p.amount) :: change p.amount ps

def ownerAfter (owner : Nat) : List InvoiceHop → Nat
  | [] => owner
  | p :: ps => ownerAfter p.recipient ps

/-- Every next signer is the last payee and every debit is funded. -/
def approved (owner value : Nat) : List InvoiceHop → Prop
  | [] => True
  | p :: ps => owner = p.signer ∧ D12Room.Payable value p.amount ∧
      p.amount ≤ p.cap ∧ approved p.recipient p.amount ps

theorem route_balance {s t : Ledger W} {first last owner value : Nat}
    {steps : List InvoiceHop}
    (start : s.leaves[first]? = some (.note owner value))
    (path : Route nf s first steps t last) :
    approved owner value steps ∧ t.reserve = s.reserve ∧
    t.leaves.length = s.leaves.length + D12Room.spendLeaves * steps.length ∧
    t.spent.length = s.spent.length + D12Room.spendMarkers * steps.length ∧
    t.leaves[last]? = some (.note (ownerAfter owner steps) (remaining value steps)) ∧
    (change value steps).sum + remaining value steps = value := by
  unfold D12Room.spendLeaves D12Room.spendMarkers
  induction path generalizing owner value with
  | stop => simp [approved, change, remaining, ownerAfter, start]
  | @next a mid final index last steps p allowed paid more ih =>
    obtain ⟨right, pos, funded, reserve, burns, leaves⟩ :=
      purchase_confined nf start paid
    have opened : mid.leaves[a.leaves.length]? = some (.note p.recipient p.amount) := by
      simp [leaves]
    obtain ⟨auth, res, n, used, out, sum⟩ := ih opened
    refine ⟨⟨right.symm, ⟨pos, funded⟩, allowed, auth⟩, res.trans reserve, ?_, ?_, out, ?_⟩
    · simp only [leaves, List.length_append, List.length_cons, List.length_nil] at n ⊢
      omega
    · simp only [burns, List.length_append, List.length_cons, List.length_nil] at used ⊢
      omega
    · simp only [change, remaining, List.sum_cons]
      omega

/-- What the wallet links decides the model's purchase. If the list
ledger performs a purchase within a 24-bit cap, D12Room.onward64 is
nonzero on the same balance, amount and cap, and its value is the change
the model appends. -/
theorem onward64_purchase {s next : Ledger W}
    {index principal supplier dummy padding owner : Nat} {balance amount cap : UInt64}
    (opening : s.leaves[index]? = some (.note owner balance.toNat))
    (paid : purchase nf s index principal supplier amount.toNat dummy padding = some next)
    (within : amount.toNat ≤ cap.toNat) (bits : cap.toNat < 16777216) :
    D12Room.onward64 balance amount cap ≠ 0 ∧
    next.leaves = s.leaves ++ [.note supplier amount.toNat,
      .note owner (D12Room.onward64 balance amount cap).toNat, .note padding 0] := by
  obtain ⟨_, pos, funded, _, _, leaves⟩ := purchase_confined nf opening paid
  have ok := (D12Room.onward64_iff balance amount cap).mpr ⟨⟨pos, funded⟩, within, bits⟩
  have sum := D12Room.split64_sum (D12Room.onward64_eq ok ▸ ok)
  have change : (D12Room.onward64 balance amount cap).toNat = balance.toNat - amount.toNat := by
    rw [D12Room.onward64_eq ok]
    omega
  exact ⟨ok, by rw [change]; exact leaves⟩

/-- Conversely, whatever D12Room.onward64 admits, the list ledger
performs for the note's owner, given two fresh nullifiers. -/
theorem purchase_of_onward64 {s : Ledger W}
    {index supplier dummy padding owner : Nat} {balance amount cap : UInt64}
    (opening : s.leaves[index]? = some (.note owner balance.toNat))
    (ok : D12Room.onward64 balance amount cap ≠ 0)
    (nonzero : 0 ∉ [nf index, dummy]) (distinct : [nf index, dummy].Nodup)
    (unused : ∀ n ∈ [nf index, dummy], n ∉ s.spent) :
    ∃ next, purchase nf s index owner supplier amount.toNat dummy padding = some next ∧
      next.reserve = s.reserve := by
  have admitted := ((D12Room.onward64_iff balance amount cap).mp ok).1
  have bought : ∃ next, purchase nf s index owner supplier amount.toNat dummy padding =
      some next := by
    simp only [purchase, opening, true_and, admitted, ↓reduceIte, post, nonzero, distinct]
    simp_all
  obtain ⟨next, done⟩ := bought
  exact ⟨next, done, (purchase_confined nf opening done).2.2.2.1⟩

#assert_std_axioms route_balance onward64_purchase purchase_of_onward64
#assert_std_axioms D12Room.room64_iff D12Room.consume_ticket D12Room.cash_or_private
#assert_std_axioms D12Room.split64_iff D12Room.split64_sum D12Room.onward64_iff D12Room.onward64_eq
end Dreggference.R1Circulation
