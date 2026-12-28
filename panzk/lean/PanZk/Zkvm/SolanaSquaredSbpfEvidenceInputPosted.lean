-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidencePosted
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceLayout
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceInputBounds
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceInputCalls

/-! Consume the parser and layout witnesses of runOne. No additional
offset, length, segment, alignment or program-key facts are required. -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

variable {mem : Heap} {sponge : SpongeRel} {p msg bytes n programAt nacc dataAt len : Word}
  {segs lastWords row later inputLen : Word} {key : Dg} {image : List Word}

theorem Posted.inputBounds (a : Posted mem msg bytes n programAt nacc len dataAt) :
    dataAt.toNat + len.toNat < 2^64 ∧ dataAt.toNat + len.toNat = bytes.toNat + 8 ∧
    len.toNat < 2^17 := by
  obtain ⟨valid, eq, start⟩ := a.length
  have small := inputLength_small (x := postedLenByte mem msg n nacc 0#64)
    (y := postedLenByte mem msg n nacc 1#64) (byteAtSpec_small ..) (fun h => (valid h).2) eq
  exact inputData_bounds a.upper a.placesLt a.bytesLt small start a.exactEnd

theorem Layout.inputTable
    (l : Layout mem sponge p msg segs lastWords row later programAt nacc len dataAt key image inputLen)
    (a : Posted mem msg bytes n programAt nacc len dataAt) (hm : msg = inputMsg mem p) :
    InputTable mem p segs l.endPos lastWords len ∧
    TailChecked mem p lastWords dataAt len key := by
  have num := places_of_posted hm a.count a.upper a.accounts
  have b := a.inputBounds.2.2
  exact ⟨InputTable.of_calls num a.placesLt (by omega) l.firstSeg l.places l.lastSeg,
    TailChecked.of_call hm l.length l.tail⟩

theorem Layout.programBytes
    (l : Layout mem sponge p msg segs lastWords row later programAt nacc len dataAt key image inputLen)
    (a : Posted mem msg bytes n programAt nacc len dataAt) (i : Nat) (hi : i < 32) :
    ((legacyProgram key).get! i).toBitVec =
      (byteAtSpec mem msg (w64 (12+32*programAt.toNat+i))).setWidth 8 :=
  legacyProgram_bytes l.address a.upper a.indexLt i hi

#assert_std_axioms Posted.inputBounds Layout.inputTable Layout.programBytes

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
