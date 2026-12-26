-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Whole.Statement

/-!
# The native amount of each consumed entry of the full vault image

This program's SSQDEPST entry stores a refund in lamports. The ledger
also has a token crossing, for which the native projection is zero.
Derive the projection of each entry from the complete slice of records
and the checked change to the native total. In particular, a positive
token quantity cannot be charged against this native queue. The separate
v3 inbox uses a different record and reserve for such quantities.
-/

namespace SolanaLift.SolanaSquared.Whole

open Dsig.Piop
open PanZk.Zkvm.HiddenSponge (turbo)
open PanZk.Zkvm.SolanaSquared (L2State Action Deposit native)
open PanZk.Zkvm.SolanaSquared.Book (Dg Broken Crossing EntryIs Vault Port amt)

set_option autoImplicit false

private def quantities (xs : List Crossing) : Nat := (xs.map fun x => x.n.toNat).sum

private theorem record_sum (xs : List Crossing) (l : List (Dg × Nat))
    (records : ∀ i (h : i < xs.length), ∃ back, l[i]? = some (back, xs[i].n.toNat)) :
    amt (l.take xs.length) = quantities xs := by
  induction xs generalizing l with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨back, h⟩ := records 0 (by simp)
    cases l with
    | nil => cases h
    | cons r l =>
      have head : r = (back, x.n.toNat) := Option.some.inj h
      subst r
      have more : amt (l.take xs.length) = quantities xs := by
        apply ih
        exact fun i hi => records (i+1) (by simp [hi])
      simp only [List.length_cons, List.take_succ_cons, amt, quantities, List.map_cons,
        List.sum_cons] at more ⊢
      rw [more]

private theorem projection (xs : List Crossing) :
    amt (flows_ xs) ≤ quantities xs ∧
    (amt (flows_ xs) = quantities xs → ∀ x ∈ xs, x.lamports = x.n.toNat) := by
  induction xs with
  | nil => simp [amt, flows_, quantities]
  | cons x xs ih =>
    have le : x.lamports ≤ x.n.toNat := by unfold Crossing.lamports; split <;> omega
    have a : amt (flows_ (x :: xs)) = x.lamports + amt (flows_ xs) := by
      simp only [amt, flows_, List.map_cons, List.sum_cons]
    have b : quantities (x :: xs) = x.n.toNat + quantities xs := by
      simp only [quantities, List.map_cons, List.sum_cons]
    rw [a, b]
    obtain ⟨tail, eq⟩ := ih
    refine ⟨by omega, ?_⟩
    intro same y mem
    rcases List.mem_cons.mp mem with rfl | rest
    · omega
    · exact eq (by omega) y rest

variable {E ι M : Type} [LawfulIntegralDomain E] [DecidableEq E] {s : Setup E ι M}

/-- One run supplies the checked native total and all the account reads.
No assumption identifies an individual debit with a share of the total. -/
theorem Setup.receipt_lamports {r : SolanaLift.Vault.Past_} {u u' : Port}
    {c : Check E (Evident M)} (nb : ¬ Broken turbo s.asked)
    (took : s.Took r u u') (prior : u.v.inbox ≤ u.v.deposits.length)
    (sh : Shown turbo s.asked s.cfg s.be s.instance_ s.room c u.v u'.v)
    (rc : s.Receipt r.before u.v.inbox (dgIn c.stmt atIns)) :
    ∀ x ∈ c.ins, x.lamports = x.n.toNat := by
  obtain ⟨_, _, _, _, _, _, books, _, act⟩ := took
  obtain ⟨extra, ext⟩ := acts_deposits act
  have same : u'.v.deposits = u.v.deposits ++ extra := ext
  have value := record_sum c.ins (u'.v.deposits.drop u.v.inbox) (by
    intro j hj
    obtain ⟨back, _, found, _⟩ := s.receipt_matches nb books sh rc j hj
    refine ⟨back, ?_⟩
    rw [List.getElem?_drop, same, List.getElem?_append_left (List.getElem?_eq_some_iff.1 found).1, found])
  have taken : amt (u'.v.deposits.take u'.v.inbox) =
      amt (u.v.deposits.take u.v.inbox) + amt (flows_ c.ins) := sh.taken_
  rw [sh.inbox, List.take_add] at taken
  have sum (a b : List (Dg × Nat)) : amt (a ++ b) = amt a + amt b := by
    simp only [amt, List.map_append, List.sum_append]
  rw [sum, value, same, List.take_append_of_le_length prior] at taken
  exact (projection c.ins).2 (Nat.add_left_cancel taken.symm)

/-- Each positive deposit in the consumed interval is of the native asset.
The exact vault entry has the same amount and the refund key read in the
settlement that crossed its index. -/
theorem Safe.consumed_amount {P : Port} {g l : L2State} {acts : List (Action (Evident M))}
    (safe : Safe s P g l acts) (nb : ¬ Broken turbo s.asked) {i : Nat} {d : Deposit}
    (lt : i < l.inbox) (queued : s.queue[i]? = some d) :
    (0 < d.amount → d.asset = native) ∧
    ∃ c ∈ s.checks, ∃ r ∈ s.runs, ∃ (u u' : Port) (j : Nat) (hj : j < c.ins.length) (back salt : Dg),
      s.Took r u u' ∧ Moved u.v u'.v ∧ i = u.v.inbox + j ∧ i < u'.v.inbox ∧
      Shown turbo s.asked s.cfg s.be s.instance_ s.room c u.v u'.v ∧
      s.ReadEntry r.before i c.ins[j] back salt ∧ EntryIs turbo s.asked d c.ins[j] ∧
      d.amount = c.ins[j].lamports ∧ P.v.deposits[i]? = some (back, d.amount) := by
  rw [safe.inbox] at lt
  obtain ⟨c, hc, u, u', j, hj, d', back, salt, sh, idx, queued', entry, am, found, r, hr,
    took, moved, prior, rc, record⟩ := safe.consumed i lt
  cases Option.some.inj (queued'.symm.trans queued)
  have lam := s.receipt_lamports nb took prior sh rc _ (List.getElem_mem hj)
  refine ⟨?_, c, hc, r, hr, u, u', j, hj, back, salt, took, moved, idx, ?_, sh, record, entry,
    am.trans lam.symm, found⟩
  · intro pos
    rcases entry with ⟨_, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨token, _⟩
    · rfl
    · rfl
    · rfl
    · exact absurd (am.trans (lam.symm.trans (Crossing.lamports_token token))) (Nat.ne_of_gt pos)
  · rw [sh.inbox, idx]
    omega

#tooth tooth_foreign_refund : ∀ {P : Port} {g l : L2State} {acts : List (Action (Evident M))} {i d},
    Safe s P g l acts → ¬ Broken turbo s.asked → i < l.inbox → s.queue[i]? = some d →
    d.asset ≠ native → d.amount = 0 := by
  intro P g l acts i d safe nb lt queued foreign
  exact Nat.eq_zero_of_not_pos fun pos => foreign ((safe.consumed_amount nb lt queued).1 pos)

#assert_std_axioms Setup.receipt_lamports Safe.consumed_amount tooth_foreign_refund

end SolanaLift.SolanaSquared.Whole
