-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SlotEncryption

/-!
# A ticket has an owner before any key of it is given

`SlotEncryption.excluded_single_use_ticket_stays_sealed` says that the keys of a ticket are given only when a locked
batch holds the ticket. It speaks of tickets and of no envelope. A member's key of a ticket opens every envelope that
is sealed under it, and whoever seals an envelope is told its ticket by the node that makes the batches. That node can
name one ticket to two senders, or one whose keys are out already: it seals an envelope of its own under the ticket,
is given the keys for that one, and reads the other with them before anything about the other is fixed
(`tooth_a_ticket_alone_is_read_by_its_giver`).

Here a ticket is leased. Whoever asks for one names a key, the *owner*. A member signs for one owner a ticket
(`SignsOnce`), and `q` such signatures are a lease (`Leased`). The sender seals only under a ticket whose lease to its
own key it has checked, and signs the one envelope it seals. A member gives its key of a ticket only for an envelope,
in inputs that a quorum sealed, that comes with a lease of the ticket and with the word of the lease's owner on that
envelope (`ReleaseRule`).

* `one_owner`: a ticket is leased to one owner, where two sets of `q` members share more than the `f` corrupt ones
  (`n + f + 1 ≤ 2 * q`: with `q = n - f`, that is `3 * f < n`). `tooth_a_bare_majority_leases_a_ticket_twice`: with
  fewer signatures it is leased to two.
* `opened_holds_the_owners_envelope`: when the keys of a ticket open, the envelope that the holder of its lease
  signed is in sealed inputs.
* `unsealed_envelope_stays_sealed`: while that envelope is in no sealed inputs, the ticket's key is with corrupt
  members alone, fewer than open it. Whoever named the ticket, and whatever else was sealed under it.
* `a_used_ticket_is_leased_to_nobody_else`: a ticket whose keys are out cannot be shown to a second sender as its own.
* `honest_members_make_a_lease`: `f` members that say nothing stop no lease, for `q ≤ n - f`.
* `premises_4_1_3`: four members, one corrupt, three sign and three open: the premises hold together and an envelope opens.

That an owner's word is on one envelope alone is a premise (`hone`): the sender keeps the owner's key and signs once,
and the signature scheme is not modelled. That a member signs one owner a ticket has to be in its log before the
signature leaves, as for a vote.
-/

namespace PanZk.Zkvm.TicketLease

set_option autoImplicit false

open PanZk.Zkvm.FractalSolanaSquared (cnt cnt_le cnt_and_or cnt_split exists_of_cnt_pos)
open PanZk.Zkvm.SlotEncryption (cnt_mono)

/-- `L j o i`: member `i` signed that ticket `j` is owner `o`'s. A member that is not corrupt signs one owner a ticket. -/
def SignsOnce (n : Nat) (corrupt : Nat → Bool) (L : Nat → Nat → Nat → Bool) : Prop :=
  ∀ i, i < n → corrupt i = false → ∀ j o o', L j o i = true → L j o' i = true → o = o'

/-- Ticket `j` is leased to owner `o`: `q` of the `n` members signed so. -/
def Leased (n q : Nat) (L : Nat → Nat → Nat → Bool) (j o : Nat) : Prop := q ≤ cnt n (L j o)

/-- **The release rule.** `R j i`: member `i` gave its key of ticket `j`. `W o j e`: owner `o`'s word is on envelope
`e` under ticket `j`. A member that is not corrupt gives its key only for an envelope that sealed inputs hold under the
ticket, with a lease of the ticket and the word of that lease's owner on the envelope. -/
def ReleaseRule (n q : Nat) (corrupt : Nat → Bool) (L W : Nat → Nat → Nat → Bool) (sealed : Nat → Prop)
    (holds : Nat → Nat → Nat → Bool) (R : Nat → Nat → Bool) : Prop :=
  ∀ i j, i < n → corrupt i = false → R j i = true →
    ∃ v e o, sealed v ∧ holds v j e = true ∧ Leased n q L j o ∧ W o j e = true

/-- The rule without leases: a key is given for a ticket that sealed inputs hold an envelope under, whosever. -/
def TicketRule (n : Nat) (corrupt : Nat → Bool) (sealed : Nat → Prop) (holds : Nat → Nat → Nat → Bool)
    (R : Nat → Nat → Bool) : Prop :=
  ∀ i j, i < n → corrupt i = false → R j i = true → ∃ v e, sealed v ∧ holds v j e = true

section Lease

variable {n q f t : Nat} {corrupt : Nat → Bool} {L W : Nat → Nat → Nat → Bool} {sealed : Nat → Prop}
  {holds : Nat → Nat → Nat → Bool} {R : Nat → Nat → Bool} {j o o' e₀ : Nat}

/-- **A ticket has one owner.** Two leases of it share a member that is not corrupt, and that one signed once. -/
theorem one_owner (hS : SignsOnce n corrupt L) (hC : cnt n corrupt ≤ f) (hq : n + f + 1 ≤ 2 * q)
    (ho : Leased n q L j o) (ho' : Leased n q L j o') : o = o' := by
  have both := cnt_and_or n (L j o) (L j o')
  have all := cnt_le n (fun i => L j o i || L j o' i)
  have part := cnt_split n (fun i => L j o i && L j o' i) corrupt
  have some : 0 < cnt n (fun i => (L j o i && L j o' i) && !corrupt i) := by
    unfold Leased at ho ho'
    omega
  obtain ⟨i, hi, h⟩ := exists_of_cnt_pos n _ some
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  exact hS i hi h.2 j o o' h.1.1 h.1.2

/-- **When the keys of a ticket open, its owner's envelope is in sealed inputs.** `hlease`: the sender checked a lease
of the ticket to its own key `o`. `hone`: it put that key's word on the envelope `e₀` and on no other. -/
theorem opened_holds_the_owners_envelope (hS : SignsOnce n corrupt L) (hC : cnt n corrupt ≤ f)
    (hq : n + f + 1 ≤ 2 * q) (hR : ReleaseRule n q corrupt L W sealed holds R) (hft : f < t)
    (hopen : t ≤ cnt n (R j)) (hlease : Leased n q L j o) (hone : ∀ e, W o j e = true → e = e₀) :
    ∃ v, sealed v ∧ holds v j e₀ = true := by
  have part := cnt_split n (R j) corrupt
  have some : 0 < cnt n (fun i => R j i && !corrupt i) := by omega
  obtain ⟨i, hi, h⟩ := exists_of_cnt_pos n _ some
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨v, e, o₁, hv, hh, hl, hw⟩ := hR i j hi h.2 h.1
  have same : o₁ = o := one_owner hS hC hq hl hlease
  rw [same] at hw
  rw [hone e hw] at hh
  exact ⟨v, hv, hh⟩

/-- **An envelope that is in no sealed inputs stays sealed**, whoever named its ticket and whatever else was sealed
under it: those that have the ticket's key are corrupt, and fewer than open it. -/
theorem unsealed_envelope_stays_sealed (hS : SignsOnce n corrupt L) (hC : cnt n corrupt ≤ f)
    (hq : n + f + 1 ≤ 2 * q) (hR : ReleaseRule n q corrupt L W sealed holds R) (hft : f < t)
    (hlease : Leased n q L j o) (hone : ∀ e, W o j e = true → e = e₀)
    (no : ∀ v, sealed v → holds v j e₀ = false)
    (S : Nat → Bool) (hSet : ∀ i, i < n → S i = true → corrupt i = true ∨ R j i = true) :
    cnt n S ≤ f ∧ cnt n S < t := by
  have part := cnt_split n S corrupt
  have none : cnt n (fun i => S i && !corrupt i) = 0 := by
    rcases Nat.eq_zero_or_pos (cnt n (fun i => S i && !corrupt i)) with z | p
    · exact z
    · obtain ⟨i, hi, h⟩ := exists_of_cnt_pos n _ p
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      rcases hSet i hi h.1 with hc | hr
      · exact absurd (h.2.symm.trans hc) (by decide)
      · obtain ⟨v, e, o₁, hv, hh, hl, hw⟩ := hR i j hi h.2 hr
        have same : o₁ = o := one_owner hS hC hq hl hlease
        rw [same] at hw
        rw [hone e hw] at hh
        exact absurd (hh.symm.trans (no v hv)) (by decide)
  omega

/-- **A ticket whose keys are out is nobody else's.** If the keys of `j` opened for an envelope of owner `o'`, no
sender is shown a lease of `j` to another key. -/
theorem a_used_ticket_is_leased_to_nobody_else (hS : SignsOnce n corrupt L) (hC : cnt n corrupt ≤ f)
    (hq : n + f + 1 ≤ 2 * q) (hR : ReleaseRule n q corrupt L W sealed holds R) (hft : f < t)
    (hopen : t ≤ cnt n (R j)) (hlease : Leased n q L j o) : ∃ v e, sealed v ∧ holds v j e = true ∧ W o j e = true := by
  have part := cnt_split n (R j) corrupt
  have some : 0 < cnt n (fun i => R j i && !corrupt i) := by omega
  obtain ⟨i, hi, h⟩ := exists_of_cnt_pos n _ some
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨v, e, o₁, hv, hh, hl, hw⟩ := hR i j hi h.2 h.1
  have same : o₁ = o := one_owner hS hC hq hl hlease
  rw [same] at hw
  exact ⟨v, e, hv, hh, hw⟩

end Lease

/-! ## Silence -/

theorem cnt_all : ∀ n : Nat, cnt n (fun _ => true) = n
  | 0 => rfl
  | n + 1 => by
    have ih := cnt_all n
    simp [cnt, ih]

/-- **`f` members that say nothing stop no lease**: when every member that is not corrupt signs, there are `q`. -/
theorem honest_members_make_a_lease {n q f : Nat} {corrupt : Nat → Bool} {L : Nat → Nat → Nat → Bool} {j o : Nat}
    (hC : cnt n corrupt ≤ f) (hq : q + f ≤ n) (all : ∀ i, i < n → corrupt i = false → L j o i = true) :
    Leased n q L j o := by
  have part := cnt_split n (fun _ => true) corrupt
  have every := cnt_all n
  have signed : cnt n (fun i => true && !corrupt i) ≤ cnt n (L j o) :=
    cnt_mono n _ _ fun i hi h => by
      simp only [Bool.true_and, Bool.not_eq_true'] at h
      exact all i hi h
  unfold Leased
  omega

/-! ## Teeth -/

/-- **Without a lease the giver of a ticket reads first.** Four members, none corrupt, by the rule that asks for the
ticket alone: the inputs that were sealed hold envelope 0 under ticket 0, every member gave its key of it, and
envelope 1, sealed under the same ticket, is in no sealed inputs. -/
theorem tooth_a_ticket_alone_is_read_by_its_giver :
    ∃ (sealed : Nat → Prop) (holds : Nat → Nat → Nat → Bool) (R : Nat → Nat → Bool),
      TicketRule 4 (fun _ => false) sealed holds R ∧ 4 ≤ cnt 4 (R 0) ∧ ∀ v, sealed v → holds v 0 1 = false :=
  ⟨fun v => v = 0, fun _ _ e => e == 0, fun _ _ => true, fun _ _ _ _ _ => ⟨0, 0, rfl, rfl⟩, by decide, fun _ _ => rfl⟩

/-- Member 0 signs for everybody, and member `o + 1` for the owner `o`, of two. -/
def twice : Nat → Nat → Nat → Bool := fun _ o i => i == 0 || (i == o + 1 && decide (o < 2))

/-- **With two signatures of four a ticket is leased twice**: `2 * q ≤ n + f`, the corrupt member signs both, and each
of the others signed once. -/
theorem tooth_a_bare_majority_leases_a_ticket_twice :
    SignsOnce 4 (fun i => i == 0) twice ∧ cnt 4 (fun i => i == 0) ≤ 1 ∧ Leased 4 2 twice 0 0 ∧ Leased 4 2 twice 0 1 := by
  refine ⟨fun i _ hc j o o' h h' => ?_, by decide, (by decide : 2 ≤ cnt 4 (twice 0 0)), (by decide : 2 ≤ cnt 4 (twice 0 1))⟩
  have hi : i ≠ 0 := fun z => by
    rw [z] at hc
    exact absurd hc (by decide)
  simp only [twice, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h h'
  omega

/-! ## The premises hold together -/

/-- Members 0, 1 and 2 sign every ticket for owner 0. -/
def calmL : Nat → Nat → Nat → Bool := fun _ o i => o == 0 && decide (i < 3)

/-- Owner 0's word is on envelope 0. -/
def calmW : Nat → Nat → Nat → Bool := fun o _ e => o == 0 && e == 0

theorem calm_leased (j : Nat) : Leased 4 3 calmL j 0 :=
  (by decide : 3 ≤ cnt 4 (fun i => ((0 : Nat) == 0 && decide (i < 3))))

/-- **Four members, one corrupt, three sign and three open.** Every premise of `opened_holds_the_owners_envelope` holds
in one world, and the keys of ticket 0 open: its conclusion is that the inputs 0 hold envelope 0, and they do. -/
theorem premises_4_1_3 :
    SignsOnce 4 (fun i => i == 3) calmL ∧ cnt 4 (fun i => i == 3) ≤ 1 ∧ 4 + 1 + 1 ≤ 2 * 3 ∧
      ReleaseRule 4 3 (fun i => i == 3) calmL calmW (fun v => v = 0) (fun _ _ e => e == 0) (fun _ i => decide (i < 3)) ∧
      3 ≤ cnt 4 (fun i => decide (i < 3)) ∧ Leased 4 3 calmL 0 0 ∧ (∀ e, calmW 0 0 e = true → e = 0) := by
  refine ⟨fun i _ _ j o o' h h' => ?_, by decide, by decide, fun i j _ _ _ => ⟨0, 0, 0, rfl, rfl, calm_leased j, rfl⟩,
    by decide, calm_leased 0, fun e h => ?_⟩
  · simp only [calmL, Bool.and_eq_true, beq_iff_eq] at h h'
    exact h.1.trans h'.1.symm
  · simp only [calmW, Bool.and_eq_true, beq_iff_eq] at h
    exact h.2

#assert_std_axioms one_owner opened_holds_the_owners_envelope unsealed_envelope_stays_sealed
  a_used_ticket_is_leased_to_nobody_else cnt_all honest_members_make_a_lease tooth_a_ticket_alone_is_read_by_its_giver
  tooth_a_bare_majority_leases_a_ticket_twice calm_leased premises_4_1_3

end PanZk.Zkvm.TicketLease
