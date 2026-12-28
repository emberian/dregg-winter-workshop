-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceInputAccounting
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceInputLegacy
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceAccountBytes

/-! Discharge both old-byte obligations using the actual data calls of the
account walk. An extension always needs the second data pass, even when all
the new bytes are zero. -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SbpfChipletSound (Touched)

set_option autoImplicit false

variable {mem : Heap} {H : Comp} {Q : Asked} {Program Curve : RegionPost}
  {p keyPtr : Word} {rows : List AccountRow}

private theorem bytesOf {c mark ret : Word} {h : Holding} {came after : Bool}
    (run : DataHeadOk mem c (kindBits after came h false) [mark] ret) :
    let len := if after then (cellLengths mem c).2 else (cellLengths mem c).1
    OldBytes mem (c + 11#64) after (len + 8#64)
      ((cellLengths mem c).1 + 8#64) (byteShlSpec 1#64 len) := by
  have flags : (kindBits after came h false).getLsbD 0 = after ∧
      dataBit (kindBits after came h false) 4 = false := by
    obtain ⟨token,mint,_,_⟩ := h
    dsimp only [kindBits]
    cases after <;> cases came <;> cases token <;> cases mint <;> decide +kernel
  have bytes := run.oldBytes
  simp only [dataField, flags.1, flags.2, Bool.not_false, maskOf_true, BitVec.and_allOnes] at bytes
  exact bytes

theorem AccountSequence.padding (s : AccountSequence H Q mem Program Curve p keyPtr rows) :
    InputPadding mem p := by
  intro a ha
  obtain ⟨r, hr, rfl⟩ := s.lookup ha
  have valid := s.valid r hr
  obtain ⟨cells, l, l'⟩ := valid.fields
  obtain ⟨_, _, _, _, access, data, _⟩ := valid
  obtain ⟨ret, before, _, after, _⟩ := data.digests
  have small := access.length
  have growth := access.growth
  dsimp only
  rw [← cells]
  unfold accountWords
  dsimp only
  rw [← l, ← l']
  intro j lo hi
  let q := j - 11
  have loc : r.view.cells + BitVec.ofNat 64 j = r.view.cells + 11#64 + w64 q := by
    rw [BitVec.add_assoc, show j = 11+q by omega, BitVec.ofNat_add]
    rfl
  have oldLen : (r.view.len + 8#64).toNat = r.view.len.toNat + 8 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [loc]
  split
  · rename_i partialWord
    have old := bytesOf before
    simp only [Bool.false_eq_true, ↓reduceIte] at old
    rw [← l] at old
    exact (old q (by omega)).2 (by omega) rfl
  · rename_i whole
    have grew : r.view.len.toNat < r.view.len'.toNat := by omega
    have ne : r.view.len ≠ r.view.len' := fun eq => Nat.ne_of_lt grew (congrArg BitVec.toNat eq)
    obtain ⟨_, run, _⟩ := after (by simp [AccountView.changed, ne])
    have notGone : r.view.gone = false := by
      cases gone : r.view.gone
      · rfl
      · exact False.elim ((Nat.not_le_of_lt grew) (access.closing gone))
    rw [notGone] at run
    have extended := bytesOf run
    simp only [↓reduceIte] at extended
    rw [← l, ← l'] at extended
    have newLen : (r.view.len' + 8#64).toNat = r.view.len'.toNat + 8 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    exact (extended q (by omega)).1 (by omega) rfl

/-- All rows at once. No separate sorting, padding, account-size or
non-wrapping-count hypotheses are needed. -/
theorem AccountSequence.input {base end_ lastWords len dict n changes machine ret dataAt : Word}
    {key : Dg} {sponge : SpongeRel}
    (s : AccountSequence H Q mem Program Curve p keyPtr rows)
    (count : changes = w64 (rows.map (AccountRow.changed mem)).sum)
    (touched : TouchResult H Q mem dict base n changes)
    (table : InputTable mem p base end_ lastWords len)
    (tr : TailChecked mem p lastWords dataAt len key)
    (run : SparseLifted mem sponge machine ret) (hs : IsComp H Q sponge)
    (hd : dict = machine + (mem (machine + 9#64)).2) (hn : n = (mem (machine + 9#64)).1)
    (inputLen : (mem (machine + 20#64)).2 = (end_ <<< 3) + (len + 40#64)) :
    let touchedRows := dictRowsFrom mem dict 0 n.toNat
    InputCoverage mem p base touchedRows ∧
    changes.toNat = (differences mem p).length ∧
    ∀ t ∈ touchedRows, if isInputWord t then
      LegacyWord mem p dataAt len key (wordPosition t).toNat t.before else t.before = 0#64 := by
  have cov := s.coverage count touched table run hs hd hn
  refine ⟨cov, ?_, cov.before table s.sizes s.padding tr run hs hd hn inputLen⟩
  rw [count, ← s.differences_eq, w64_toNat (differences_bound s.sizes)]

#assert_std_axioms AccountSequence.padding AccountSequence.input

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
