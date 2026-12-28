-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceInputKeyBytes
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceInputSerialize

/-! From the checked positions of the posted message, prove that reading
instruction bytes never wraps and the deployed program's id really is
the selected message key. -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

variable {mem : Heap} {p msg bytes n programAt nacc dataAt len base end_ lastWords : Word}
  {key : Dg}

theorem inputData_bounds {long : Prop} [Decidable long]
    (upper : n.toNat < 128) (count : nacc.toNat < 128)
    (bytesLt : bytes.toNat < 2^16) (small : len.toNat < 2^32)
    (start : dataAt = if long then indicesAtSpec n + nacc + 2#64 else indicesAtSpec n + nacc + 1#64)
    (stop : dataAt + len = bytes + 8#64) :
    dataAt.toNat + len.toNat < 2^64 ∧ dataAt.toNat + len.toNat = bytes.toNat + 8 ∧
    len.toNat < 2^17 := by
  have atLt : dataAt.toNat < 2^16 := by
    rw [start]
    split <;> simp only [indicesAtSpec, BitVec.toNat_add, BitVec.toNat_ofNat,
      BitVec.toNat_shiftLeft, Nat.shiftLeft_eq] <;> omega
  have eq := congrArg BitVec.toNat stop
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat] at eq
  omega

theorem legacyProgram_bytes (address : key = keyAtSpec mem msg programAt)
    (upper : n.toNat < 128) (indexLt : programAt.toNat < n.toNat) (i : Nat) (hi : i < 32) :
    ((legacyProgram key).get! i).toBitVec =
      (byteAtSpec mem msg (w64 (12+32*programAt.toNat+i))).setWidth 8 := by
  rw [address, legacyProgram, inputBytes_get _ _ _ hi]
  exact keyAtSpec_byte mem msg programAt (by omega) i hi

theorem InputTable.bytes_size (table : InputTable mem p base end_ lastWords len)
    (short : len.toNat < 2^17) (dataAt : Word) (key : Dg) :
    (legacyBytes mem p dataAt len key).size = ((end_ <<< 3) + (len + 40#64)).toNat ∧
    (legacyBytes mem p dataAt len key).size < 2^32 := by
  have fit := table.records.fits
  have count := table.records.bound
  rw [legacyBytes_size, ← table.records.endAt, BitVec.toNat_add, BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

#assert_std_axioms inputData_bounds legacyProgram_bytes InputTable.bytes_size

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
