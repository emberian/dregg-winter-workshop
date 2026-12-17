-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.R1Circulation

/-!
Repeated private purchases on an ordered D12 ledger. Each recipient spends
only the note just earned at the first newly appended position. Separate
authorization and proof admission are required at every step. The theorem
counts exactly the residual purchasing power along that route. It neither
assumes a public exit nor gives a supplier discretion over upstream change.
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
  | p :: ps => owner = p.signer ∧ 0 < p.amount ∧ p.amount < value ∧
      p.amount ≤ p.cap ∧ approved p.recipient p.amount ps

theorem route_balance {s t : Ledger W} {first last owner value : Nat}
    {steps : List InvoiceHop}
    (start : s.leaves[first]? = some (.note owner value))
    (path : Route nf s first steps t last) :
    approved owner value steps ∧ t.reserve = s.reserve ∧
    t.leaves.length = s.leaves.length + 3 * steps.length ∧
    t.spent.length = s.spent.length + 2 * steps.length ∧
    t.leaves[last]? = some (.note (ownerAfter owner steps) (remaining value steps)) ∧
    (change value steps).sum + remaining value steps = value := by
  induction path generalizing owner value with
  | stop => simp [approved, change, remaining, ownerAfter, start]
  | @next a mid final index last steps p allowed paid more ih =>
    obtain ⟨right, pos, funded, reserve, burns, leaves⟩ :=
      purchase_confined nf start paid
    have opened : mid.leaves[a.leaves.length]? = some (.note p.recipient p.amount) := by
      simp [leaves]
    obtain ⟨auth, res, n, used, out, sum⟩ := ih opened
    refine ⟨⟨right.symm, pos, funded, allowed, auth⟩, res.trans reserve, ?_, ?_, out, ?_⟩
    · simp only [leaves, List.length_append, List.length_cons, List.length_nil] at n ⊢
      omega
    · simp only [burns, List.length_append, List.length_cons, List.length_nil] at used ⊢
      omega
    · simp only [change, remaining, List.sum_cons]
      omega

#assert_std_axioms route_balance
end Dreggference.R1Circulation

namespace Dreggference.R1Circulation
/- The capacity check matches dreggfi_router/ledger.rs. The ledger reserves
three leaves, two spent markers and two delivery records for each ticket.
The quantity here is checkpoint space, independent of the note balance. -/
def room (leaves markers memos tickets : Nat) : Prop :=
  leaves ≤ 8192 ∧ markers ≤ 16384 ∧ memos ≤ 2048 ∧
  tickets ≤ (2048 - memos) / 2 ∧ tickets ≤ (8192 - leaves) / 3 ∧
  tickets ≤ (16384 - markers) / 2

theorem consume_ticket (l n m t : Nat) :
    room l n m (t + 1) ↔ room (l + 3) (n + 2) (m + 2) t := by
  unfold room
  omega

theorem cash_or_private {l n m t : Nat} (before : room l n m (t + 1)) :
    room (l + 3) (n + 2) m t ∧ room (l + 3) (n + 2) (m + 2) t := by
  exact ⟨by unfold room at *; omega, (consume_ticket l n m t).mp before⟩

/-- If a new ordinary spend fits while a ticket is outstanding, the
remaining ticket can still be used for either form of spend afterwards. -/
theorem unrelated_preserves_choice {l n m t : Nat}
    (admitted : room (l + 3) (n + 2) (m + 2) (t + 1)) :
    room (l + 6) (n + 4) (m + 2) t ∧ room (l + 6) (n + 4) (m + 4) t :=
  cash_or_private admitted

#assert_std_axioms consume_ticket cash_or_private unrelated_preserves_choice
end Dreggference.R1Circulation
