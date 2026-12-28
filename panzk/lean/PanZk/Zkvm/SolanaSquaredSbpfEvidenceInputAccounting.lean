-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceInputAccounts
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceInputCoverage

/-! Match region 31's count to the list of per-key changes, then region 26's
count to the same list. This also covers keys absent from the instruction. -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

variable {mem : Heap} {H : Comp} {Q : Asked} {Program Curve : RegionPost}
  {p keyPtr : Word} {rows : List AccountRow}

theorem AccountSequence.lookup (s : AccountSequence H Q mem Program Curve p keyPtr rows)
    {a : Word} (ha : a.toNat < (keyCount mem (inputMsg mem p)).toNat) :
    ∃ r ∈ rows, r.view.i = a := by
  have h := List.mem_range.mpr ha
  rw [← s.indices] at h
  obtain ⟨r, hr, eq⟩ := List.mem_map.mp h
  exact ⟨r, hr, BitVec.eq_of_toNat_eq eq⟩

/-- Lookup in the checked account walk returns the row at the requested
message index together with the evidence for those very cells and images. -/
theorem AccountSequence.lookupValid (s : AccountSequence H Q mem Program Curve p keyPtr rows)
    {a : Word} (ha : a.toNat < (keyCount mem (inputMsg mem p)).toNat) :
    ∃ r ∈ rows, r.view.i = a ∧ r.Valid H Q mem Program Curve p keyPtr := by
  obtain ⟨r, hr, index⟩ := s.lookup ha
  exact ⟨r, hr, index, s.valid r hr⟩

theorem AccountRow.Valid.fields {r : AccountRow} (rd : r.Valid H Q mem Program Curve p keyPtr) :
    r.view.cells = cellsAtKey mem p r.view.i ∧
    r.view.len = (cellLengths mem r.view.cells).1 ∧
    r.view.len' = (cellLengths mem r.view.cells).2 := by
  obtain ⟨_, _, _, read, _⟩ := rd
  refine ⟨read.record.1, ?_⟩
  unfold AccountView.len AccountView.len'
  rw [read.b, read.a]
  exact ⟨rfl, rfl⟩

theorem AccountSequence.sizes (s : AccountSequence H Q mem Program Curve p keyPtr rows) :
    InputSizes mem p := by
  intro a ha
  obtain ⟨r, _, rfl, valid⟩ := s.lookupValid ha
  obtain ⟨cells, l, l'⟩ := valid.fields
  obtain ⟨_, _, _, _, access, _⟩ := valid
  dsimp only
  rw [← cells, ← l, ← l']
  exact ⟨access.length, access.growth⟩

theorem AccountSequence.differences_eq (s : AccountSequence H Q mem Program Curve p keyPtr rows) :
    (differences mem p).length = (rows.map (AccountRow.changed mem)).sum := by
  unfold differences
  rw [← s.indices, List.flatMap_map]
  have all := s.valid
  clear s
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    rw [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons,
      ih (fun t ht => all t (List.mem_cons_of_mem _ ht))]
    congr 1
    obtain ⟨c, l, l'⟩ := (all r List.mem_cons_self).fields
    simp only [Function.comp_apply, differentAt, BitVec.ofNat_toNat, BitVec.setWidth_eq,
      List.length_map, AccountRow.changed, AccountView.span, l, l', c]
    rfl

theorem AccountSequence.coverage {base end_ lastWords len dict n changes machine ret : Word}
    {sponge : SpongeRel}
    (s : AccountSequence H Q mem Program Curve p keyPtr rows)
    (count : changes = w64 (rows.map (AccountRow.changed mem)).sum)
    (touched : TouchResult H Q mem dict base n changes)
    (table : InputTable mem p base end_ lastWords len)
    (run : SparseLifted mem sponge machine ret) (hs : IsComp H Q sponge)
    (hd : dict = machine + (mem (machine + 9#64)).2) (hn : n = (mem (machine + 9#64)).1) :
    InputCoverage mem p base (dictRowsFrom mem dict 0 n.toNat) := by
  apply touched.coverage table s.sizes run hs hd hn
  rw [s.differences_eq, count]
  rfl

#assert_std_axioms AccountSequence.lookup AccountSequence.lookupValid
  AccountSequence.sizes AccountSequence.differences_eq
  AccountSequence.coverage

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
