-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceInputSerialize
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceInputAccounting

/-! Literal bytes of the legacy ABI. A duplicate is an index followed by
seven zero bytes. A fresh record consists of the eleven checked header
words, exactly the original data bytes, alignment and growth space, and
eight bytes of rent epoch. -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

variable {mem : Heap} {p i base end_ : Word}

theorem legacyRecordBytes_duplicate (layout : RecordLayout mem p base end_)
    (lt : i.toNat < (places mem p).toNat)
    (dup : (firstAtKey mem p (placeKey mem p i)).toNat < i.toNat) :
    let first := firstAtKey mem p (placeKey mem p i)
    let b := legacyRecordBytes mem p i
    b.size = 8 ∧ ∀ k < 8, (b.get! k).toBitVec = if k = 0 then first.setWidth 8 else 0#8 := by
  simp only [legacyRecordBytes, recordWords, dup, ↓reduceIte, inputBytes_size]
  refine ⟨trivial, ?_⟩
  intro k hk
  rw [inputBytes_get _ _ _ hk, Nat.mod_eq_of_lt hk]
  simp only [legacyRecordWord, dup, ↓reduceIte]
  split
  · rename_i zero
    simp [inputByte, zero]
  · rename_i nz
    have shift : firstAtKey mem p (placeKey mem p i) >>> (8*k) = 0#64 := by
      have bound := layout.bound
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt]
      · rfl
      · exact Nat.lt_of_lt_of_le (show (firstAtKey mem p (placeKey mem p i)).toNat < 2^8 by omega)
          (Nat.pow_le_pow_right (by decide) (by omega))
    rw [inputByte, shift]
    rfl

private theorem data_byte (mem : Heap) (c : Word) (k : Nat) :
    inputByte (legacyDataWord mem c (k/8)) (k%8) =
      if k < 88 + (cellLengths mem c).1.toNat then
        inputByte (mem (c + w64 (k/8))).1 (k%8) else 0#8 := by
  unfold legacyDataWord
  dsimp only
  split
  · rw [ite_eq_left (by omega)]
    rfl
  split
  · rw [inputByte_mask _ _ _ (by omega)]
    split <;> split <;> first | rfl | omega
  · rw [inputByte_zero, ite_eq_right (by omega)]

private theorem before_rent {k n : Nat} (lt : k < 8 * ((n+7)/8+1292))
    (notLast : k/8+1 ≠ (n+7)/8+1292) : k < 88 + ((n+7)/8)*8 + 10240 := by
  have earlier (a m : Nat) (h : a < 8 * (m+1)) (ne : a/8+1 ≠ m+1) : a < 8*m := by
    omega
  have adjust (m : Nat) : 8*(m+1291) = 88 + m*8 + 10240 := by omega
  rw [← adjust]
  exact earlier k ((n+7)/8 + 1291) lt notLast

set_option maxRecDepth 4096 in
theorem legacyRecordBytes_fresh (first : firstAtKey mem p (placeKey mem p i) = i) :
    let c := cellsAtKey mem p (placeKey mem p i)
    let n := (cellLengths mem c).1.toNat
    let rent := 88 + ((n+7)/8)*8 + 10240
    let b := legacyRecordBytes mem p i
    b.size = rent+8 ∧ ∀ k < b.size,
      (b.get! k).toBitVec =
        if k < 88+n then inputByte (mem (c + w64 (k/8))).1 (k%8)
        else if k < rent then 0#8 else 255#8 := by
  simp only [legacyRecordBytes, inputBytes_size, recordWords, first, Nat.lt_irrefl, ↓reduceIte]
  refine ⟨by omega, ?_⟩
  intro k hk
  rw [inputBytes_get _ _ _ hk]
  simp only [legacyRecordWord, first, Nat.lt_irrefl, ↓reduceIte, recordWords]
  split
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    exact (by decide +kernel : ∀ n : Fin 8, inputByte 0xffffffffffffffff#64 n.val = 255#8)
      ⟨k%8, by omega⟩
  · rename_i notLast
    rw [data_byte, ite_eq_left (before_rent hk notLast)]

theorem AccountRow.Valid.header {r : AccountRow} {H : Comp} {Q : Asked}
    {Program Curve : RegionPost} {keyPtr : Word} (a : r.Valid H Q mem Program Curve p keyPtr) :
    accountHeader mem (cellsAtKey mem p r.view.i) false =
      [headerFlags r.view.payer r.view.writable r.view.program] ++ r.view.key.words ++
        r.view.owner.words ++ [r.view.lam, r.view.len] := by
  obtain ⟨cells, _⟩ := a.fields
  obtain ⟨_, _, _, rd, _⟩ := a
  rw [← cells, ← rd.flags, ← rd.address]
  unfold AccountView.owner AccountView.lam AccountView.len
  rw [rd.b]
  rfl

#assert_std_axioms legacyRecordBytes_duplicate legacyRecordBytes_fresh AccountRow.Valid.header

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
