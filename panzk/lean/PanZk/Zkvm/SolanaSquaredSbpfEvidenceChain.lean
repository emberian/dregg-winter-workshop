-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceCommon
import PanZk.Zkvm.SolanaSquaredSbpfClosing

/-! The common claim accumulator of a sequence of messages. A step is
indexed by its advice pointer, its claim, and its successor pointer.
The caller supplies the individual message readings. No uniqueness of
heap pointers or injectivity of the compression function is needed. -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.Closing (EvidenceBatch EvidenceHeld)

set_option autoImplicit false

abbrev MessageStep := Word → Dg → Word → Prop

/-- End at the null successor. A pointer by itself does not certify a step. -/
inductive Messages (step : MessageStep) : Word → List Dg → Prop
  | done : Messages step 0#64 []
  | cons {p next : Word} {claim : Dg} {rest : List Dg} :
      step p claim next → Messages step next rest → Messages step p (claim :: rest)

/-- The entry checks the positive count. Thus a recursive call with a
positive remaining count always extends the same non-wrapping chain. -/
def MessagePost (H : Comp) (Q : Asked) (mem : Heap) (step : MessageStep) : RegionPost :=
  fun p left cs ret => 0 < left.toNat →
    ∃ claims, Messages step p claims ∧ claims.length = left.toNat ∧
      ChainIn H Q (dgAt cs 0) claims ∧
      chainFrom H (dgAt cs 0) claims = recAt mem ret

variable {H : Comp} {Q : Asked} {mem : Heap} {step : MessageStep}
  {E : Type} {be : Backend E} {inst : Dg}

theorem MessagePost.cons {p next left ret : Word} {claim acc : Dg}
    (run : step p claim next) (asked : Q acc claim)
    (tail : if left - 1#64 = 0#64 then next = 0#64 ∧ recAt mem ret = H acc claim
      else MessagePost H Q mem step next (left - 1#64) (H acc claim).words ret) :
    MessagePost H Q mem step p left acc.words ret := by
  intro pos
  have sub : (left - 1#64).toNat = left.toNat - 1 := by
    have h : (1#64 : Word) ≤ left := by rw [BitVec.le_def]; exact pos
    rw [BitVec.toNat_sub_of_le h]
    rfl
  split at tail
  · rename_i last
    rw [last, show (0#64 : Word).toNat = 0 by decide] at sub
    obtain ⟨rfl, endAt⟩ := tail
    exact ⟨[claim], .cons run .done, by simp only [List.length_cons, List.length_nil]; omega,
      ⟨asked, trivial⟩, endAt.symm⟩
  · rename_i more
    have smaller : 0 < (left - 1#64).toNat := Nat.pos_of_ne_zero fun h =>
      more (BitVec.eq_of_toNat_eq h)
    obtain ⟨rest, walk, size, chain, endAt⟩ := tail smaller
    exact ⟨claim :: rest, .cons run walk, by rw [List.length_cons, size, sub]; omega,
      ⟨asked, chain⟩, endAt⟩

/-- Assemble the discharges in message order. In particular, the claim list
is preserved exactly, including multiplicities. -/
theorem Messages.discharges {p : Word} {claims : List Dg} (run : Messages step p claims)
    (read : ∀ p claim next, step p claim next → EvidenceHeld H Q be inst claim) :
    ∃ ds : List (Discharge E), ds.length = claims.length ∧
      (∀ d ∈ ds, ∃ tx slot fee items e, d = .evidence tx slot fee items e) ∧
      ds.all (Discharge.ok (H := H) be) = true ∧
      (∀ d ∈ ds, d.Hashed H Q inst) ∧ ds.map (Discharge.claim H inst) = claims := by
  induction run with
  | done => exact ⟨[], rfl, by simp, rfl, by simp, rfl⟩
  | @cons p next claim rest first _ ih =>
    obtain ⟨tx, slot, fee, items, ev, valid, hashed, eq⟩ := read p claim next first
    obtain ⟨ds, len, kinds, ok, queries, claimsEq⟩ := ih
    refine ⟨.evidence tx slot fee items ev :: ds, by simp [len],
      List.forall_mem_cons.mpr ⟨⟨tx, slot, fee, items, ev, rfl⟩, kinds⟩,
      ?_, List.forall_mem_cons.mpr ⟨hashed, queries⟩, ?_⟩
    · simp only [List.all_cons, valid, ok, Bool.and_true]
    · rw [List.map_cons, eq, claimsEq]

theorem evidenceBatch_of_messages {p count ret : Word} {acc : Dg}
    (run : MessagePost H Q mem step p count acc.words ret)
    (positive : 0 < count.toNat) (bounded : count.toNat < 65)
    (read : ∀ p claim next, step p claim next → EvidenceHeld H Q be inst claim) :
    ∃ ds, EvidenceBatch H Q be inst acc (recAt mem ret) count ds := by
  obtain ⟨claims, walk, size, chain, endAt⟩ := run positive
  obtain ⟨ds, len, kinds, ok, hashed, eq⟩ := walk.discharges read
  exact ⟨ds, positive, bounded, len.trans size, kinds, ok, hashed, by rw [eq]; exact chain,
    by rw [eq]; exact endAt⟩

#assert_std_axioms MessagePost.cons Messages.discharges evidenceBatch_of_messages

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
