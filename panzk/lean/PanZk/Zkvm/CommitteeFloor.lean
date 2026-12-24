-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.CommitteeHandover

/-!
# A member of a committee forgets what is long settled

What a member signed is in its log, so that after a restart it does not sign another header at the same number. A log that keeps all of it grows for as long as the network lives. The node drops what is
of numbers that L1 has settled long ago, and writes down the number below which it did (`WalRecord::CommitteeFloor`). Below that floor it signs nothing, whatever it is asked.

`forgets_and_keeps`: such a member keeps the second rule of `CommitteeHandover.Keeps`, one header a number, over all that it ever signed, as one that forgets nothing does.
`log_is_short`: its log has one entry at most for each number from the floor to the last one it signed.
`tooth_a_member_that_only_forgets` is the member that drops its records and writes no floor: it signs twice.

Left out: votes and releases, which the node keeps by the same floor, and why nobody needs an old answer. A sequencer that was away opens again the batches that others settled for it; the node's floor
stays as many numbers behind L1 as a sequencer may have unsettled.
-/

namespace PanZk.Zkvm.CommitteeFloor

open PanZk.Zkvm.CommitteeHandover (Header)

set_option autoImplicit false

/-- What a member goes by: its floor, and the headers it signed that are in its log. -/
structure Log where
  floor : Nat
  said : List Header

/-- A member with everything that it ever signed. A restart changes neither: the log is on the disk before a signature is sent. -/
structure Member where
  log : Log
  ever : List Header

/-- What it does. `sign`: a header whose number is not below the floor, and at whose number the log has no other. `forget`: raise the floor, and drop what is below it. -/
inductive Step : Member → Member → Prop where
  | sign (m : Member) (h : Header) (above : m.log.floor ≤ h.seq) (one : ∀ x ∈ m.log.said, x.seq ≠ h.seq) :
      Step m ⟨⟨m.log.floor, h :: m.log.said⟩, h :: m.ever⟩
  | again (m : Member) (h : Header) (there : h ∈ m.log.said) : Step m ⟨m.log, h :: m.ever⟩
  | forget (m : Member) (floor : Nat) (up : m.log.floor ≤ floor) : Step m ⟨⟨floor, m.log.said.filter (floor ≤ ·.seq)⟩, m.ever⟩

inductive Reached : Member → Prop where
  | new : Reached ⟨⟨0, []⟩, []⟩
  | next {m n : Member} (r : Reached m) (s : Step m n) : Reached n

/-- Everything it signed is in its log or below its floor, and the log has one header a number. -/
structure Good (m : Member) : Prop where
  there : ∀ h ∈ m.ever, h ∈ m.log.said ∨ h.seq < m.log.floor
  above : ∀ h ∈ m.log.said, m.log.floor ≤ h.seq
  one : m.log.said.Pairwise fun a b => a.seq ≠ b.seq
  once : ∀ h ∈ m.ever, ∀ h' ∈ m.ever, h.seq = h'.seq → h = h'

theorem one_of {l : List Header} (p : l.Pairwise fun a b => a.seq ≠ b.seq) {h h' : Header} (m : h ∈ l) (m' : h' ∈ l) (e : h.seq = h'.seq) : h = h' := by
  induction p with
  | nil => simp at m
  | @cons a l far _ ih =>
    rcases List.mem_cons.1 m with rfl | n <;> rcases List.mem_cons.1 m' with rfl | n'
    · rfl
    · exact absurd e (far _ n')
    · exact absurd e.symm (far _ n)
    · exact ih n n'

theorem reached_good {m : Member} (r : Reached m) : Good m := by
  induction r with
  | new => exact ⟨by simp, by simp, .nil, by simp⟩
  | @next m n _ s g =>
    cases s with
    | sign h above one =>
      have new : ∀ x ∈ m.ever, x.seq ≠ h.seq := fun x mx e => by
        rcases g.there x mx with t | t
        · exact one x t e
        · omega
      refine ⟨?_, ?_, List.pairwise_cons.2 ⟨fun x mx e => one x mx e.symm, g.one⟩, ?_⟩
      · intro x mx
        rcases List.mem_cons.1 mx with rfl | mx
        · exact .inl List.mem_cons_self
        · exact (g.there x mx).imp_left (List.mem_cons_of_mem _)
      · intro x mx
        rcases List.mem_cons.1 mx with rfl | mx
        · exact above
        · exact g.above x mx
      · intro x mx y my e
        rcases List.mem_cons.1 mx with rfl | nx <;> rcases List.mem_cons.1 my with rfl | ny
        · rfl
        · exact absurd e.symm (new y ny)
        · exact absurd e (new x nx)
        · exact g.once x nx y ny e
    | again h there =>
      have same : ∀ x ∈ m.ever, x.seq = h.seq → x = h := fun x mx e => by
        rcases g.there x mx with t | t
        · exact one_of g.one t there e
        · have := g.above h there; omega
      refine ⟨?_, g.above, g.one, ?_⟩
      · intro x mx
        rcases List.mem_cons.1 mx with rfl | mx
        · exact .inl there
        · exact g.there x mx
      · intro x mx y my e
        rcases List.mem_cons.1 mx with rfl | nx <;> rcases List.mem_cons.1 my with rfl | ny
        · rfl
        · exact (same y ny e.symm).symm
        · exact same x nx e
        · exact g.once x nx y ny e
    | forget floor up =>
      refine ⟨?_, ?_, g.one.filter _, g.once⟩
      · intro x mx
        show x ∈ m.log.said.filter (floor ≤ ·.seq) ∨ x.seq < floor
        rcases g.there x mx with t | t
        · by_cases l : floor ≤ x.seq
          · exact .inl (List.mem_filter.2 ⟨t, by simpa using l⟩)
          · exact .inr (by omega)
        · exact .inr (Nat.lt_of_lt_of_le t up)
      · intro x mx
        simpa using (List.mem_filter.1 mx).2

/-- **It never signs two headers at one number**, over all that it ever signed, though its log has lost most of it. With `hsig` what it signed, this is `CommitteeHandover.Keeps.once`. -/
theorem forgets_and_keeps {m : Member} (r : Reached m) {h h' : Header} (a : h ∈ m.ever) (b : h' ∈ m.ever) (e : h.seq = h'.seq) : h = h' :=
  (reached_good r).once h a h' b e

/-- **Its log is as long as the numbers since the floor.** -/
theorem log_is_short {m : Member} (r : Reached m) {top : Nat} (below : ∀ h ∈ m.log.said, h.seq < top) : m.log.said.length ≤ top - m.log.floor := by
  have g := reached_good r
  have nodup : (m.log.said.map fun h => h.seq - m.log.floor).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    refine g.one.imp_of_mem fun {a b} ma mb ne => ?_
    have := g.above a ma; have := g.above b mb; omega
  have sub : (m.log.said.map fun h => h.seq - m.log.floor) ⊆ List.range (top - m.log.floor) := by
    intro x mx
    obtain ⟨h, mh, rfl⟩ := List.mem_map.1 mx
    have := g.above h mh; have := below h mh
    exact List.mem_range.2 (by omega)
  simpa using nodup.length_le_of_subset sub

/-- What a member would do that dropped its records and wrote no floor. -/
inductive Careless : Member → Member → Prop where
  | keeps {m n : Member} (s : Step m n) : Careless m n
  | drop (m : Member) : Careless m ⟨⟨m.log.floor, []⟩, m.ever⟩

/-- **Without the floor it signs twice.** -/
#tooth tooth_a_member_that_only_forgets : ∃ a b c : Member, Reached a ∧ Careless a b ∧ Careless b c ∧ ∃ h ∈ c.ever, ∃ h' ∈ c.ever, h.seq = h'.seq ∧ h ≠ h' := by
  let one : Header := ⟨0, 0, 5⟩
  let two : Header := ⟨0, 0, 6⟩
  exact ⟨⟨⟨0, [one]⟩, [one]⟩, ⟨⟨0, []⟩, [one]⟩, ⟨⟨0, [two]⟩, [two, one]⟩, .next .new (.sign _ one (Nat.le_refl _) (by simp)), .drop _,
    .keeps (.sign ⟨⟨0, []⟩, [one]⟩ two (Nat.le_refl _) (by simp)), one, by simp, two, by simp, rfl, by decide⟩

#assert_std_axioms reached_good forgets_and_keeps log_is_short

end PanZk.Zkvm.CommitteeFloor
