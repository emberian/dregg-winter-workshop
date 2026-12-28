-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceInputFold
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceInputDistinct

/-! The ordered ledger evidence of the emitted account pass. No injectivity
assumption on message keys is needed. The proof uses region 33's checked
permutation, then discards program rows while preserving key distinctness. -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

variable {mem : Heap} {H : Comp} {Q : Asked} {Program Curve : RegionPost}
  {p keyPtr ret order result : Word} {rows : List AccountRow}

theorem AccountSequence.bound (s : AccountSequence H Q mem Program Curve p keyPtr rows)
    {r : AccountRow} (hr : r ∈ rows) : r.view.i.toNat < (keyCount mem (inputMsg mem p)).toNat := by
  apply List.mem_range.mp
  rw [← s.indices]
  exact List.mem_map.mpr ⟨r, hr, rfl⟩

private theorem writes_sublist (rows : List AccountRow) :
    (((rows.flatMap AccountRow.items).filterMap EvItem.write?).map (·.1)).Sublist
      (rows.map (·.view.key)) := by
  induction rows with
  | nil => exact .slnil
  | cons r rs ih =>
    rw [List.flatMap_cons, List.map_cons, AccountRow.items]
    split
    · exact ih.cons _
    · exact ih.cons_cons _

theorem AccountSequence.nodup (s : AccountSequence H Q mem Program Curve p keyPtr rows)
    (sort : DistinctOk mem 0#64 order
      ([inputMsg mem p, keyCount mem (inputMsg mem p)] ++ Dg.zero.words) result) :
    (((rows.flatMap AccountRow.items).filterMap EvItem.write?).map (·.1)).Nodup := by
  have inj : ∀ r ∈ rows, ∀ t ∈ rows, r.view.key = t.view.key → r.view.i.toNat = t.view.i.toNat := by
    intro r hr t ht eq
    obtain ⟨_, _, _, rd, _⟩ := s.valid r hr
    obtain ⟨_, _, _, td, _⟩ := s.valid t ht
    rw [rd.key, td.key] at eq
    exact congrArg BitVec.toNat (sort.injective (s.bound hr) (s.bound ht) eq)
  have nd : (rows.map (·.view.i.toNat)).Nodup := by rw [s.indices]; exact List.nodup_range
  apply List.Nodup.sublist (writes_sublist rows)
  clear s
  induction rows with
  | nil => exact List.nodup_nil
  | cons r rs ih =>
    rw [List.map_cons, List.nodup_cons] at nd ⊢
    constructor
    · intro member
      obtain ⟨t, ht, eq⟩ := List.mem_map.mp member
      apply nd.1
      exact List.mem_map.mpr ⟨t, ht, inj t (List.mem_cons_of_mem _ ht) r List.mem_cons_self eq⟩
    · exact ih (fun t ht u hu => inj t (List.mem_cons_of_mem _ ht) u (List.mem_cons_of_mem _ hu)) nd.2

theorem AccountSequence.items (s : AccountSequence H Q mem Program Curve p keyPtr rows)
    (tx : Dg) :
    ∀ x ∈ rows.flatMap AccountRow.items, EvItem.Hashed H Q tx x ∧ x.good = true := by
  intro x hx
  obtain ⟨r, hr, hx⟩ := List.mem_flatMap.mp hx
  obtain ⟨_, _, _, _, access, data, hashes⟩ := s.valid r hr
  unfold AccountRow.items at hx
  split at hx
  · contradiction
  · rw [List.mem_singleton.mp hx]
    exact (AccountRow.checked access data hashes tx).2

theorem AccountOk.effects {tx0 tx claim : Dg} {slot later changes : Word}
    (ok : AccountOk H Q mem Program Curve 0#64 p
      (tx0.words ++ (chain H [tx, Book.posted]).words ++ [0#64,0#64,keyPtr,later]) ret)
    (pos : 0 < (keyCount mem (inputMsg mem p)).toNat)
    (sort : DistinctOk mem 0#64 order
      ([inputMsg mem p, keyCount mem (inputMsg mem p)] ++ Dg.zero.words) result)
    (start : ChainIn H Q Dg.zero [tx, Book.posted])
    (readTx : recAt mem (mem (mem ret).1).1 = tx)
    (sums : mem (mem ret).2 = (0#64, changes))
    (asked : Q (recAt mem (mem (mem ret).1).2) (evEnd feeW slot))
    (endEq : claim = H (recAt mem (mem (mem ret).1).2) (evEnd feeW slot)) :
    ∃ rows : List AccountRow,
      Effects H Q tx slot claim (.posted :: rows.flatMap AccountRow.items) ∧
      AccountSequence H Q mem Program Curve p keyPtr rows ∧
      ChainIn H Q tx0 (rows.flatMap AccountRow.keys) ∧
      tx = chainFrom H tx0 (rows.flatMap AccountRow.keys) ∧
      changes = w64 (rows.map (AccountRow.changed mem)).sum := by
  obtain ⟨xs, seq, txIn, txOut, body, out, count⟩ := ok.sequence pos (by rw [sums]) readTx
  rw [sums] at count
  exact ⟨xs, Effects.of_writes start body out asked endEq (seq.items tx) (seq.nodup sort),
    seq, txIn, txOut, count⟩

#assert_std_axioms AccountSequence.bound AccountSequence.nodup AccountSequence.items AccountOk.effects

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
