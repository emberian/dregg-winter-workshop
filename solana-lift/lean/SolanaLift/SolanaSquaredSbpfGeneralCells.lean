-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.SolanaSquaredSbpfGeneralReadback
import SolanaLift.SolanaSquaredSbpfGeneralAccounts
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceInputReadback
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceInputSerialized

/-! # A fresh instruction account in the returned buffer

Coverage and padding refer to the same physical record. A later reference
to the same account does not have a second copy of these bytes.
-/

namespace SolanaLift.SolanaSquared.SbpfGeneral

open Svm PanZk.Zkvm PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book (Word Dg)
open PanZk.Zkvm.SolanaSquared.SbpfEvidence
open SolanaLift.SolanaSquared.SbpfEvidence (byteOfWord byteArray_ext_get! get!_extract_ba)

set_option autoImplicit false

variable {mem : Heap} {p base end_ lastWords dataAt len i : Word} {key : Dg}
  {c : Call}

private theorem record_mono {m n : Nat} (le : m ≤ n) :
    recordStart mem p m ≤ recordStart mem p n := by
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [recordStart]; omega

def Stored (buf : ByteArray) (pos : Nat) (w : Word) : Prop :=
  8 * pos + 8 ≤ buf.size ∧
  (∀ k < 8, buf.get! (8 * pos + k) = byteOfWord w k) ∧ loadLE buf (8 * pos) 8 = w.toNat

theorem fresh_cell (cov : InputCoverage mem p base c.dict)
    (table : InputTable mem p base end_ lastWords len) (sizes : InputSizes mem p)
    (pad : InputPadding mem p) (hi : i.toNat < (places mem p).toNat)
    (fresh : firstAtKey mem p (placeKey mem p i) = i)
    (short : len.toNat < 2^17) (fit : dataAt.toNat + len.toNat < 2^64)
    (size : (legacyBytes mem p dataAt len key).size = c.inputLen.toNat)
    (j : Nat) (hj : j < accountWords mem (cellsAtKey mem p (placeKey mem p i))) :
    Stored (c.output (legacyBytes mem p dataAt len key)) (recordStart mem p i.toNat + j)
      (accountCell mem p (placeKey mem p i, j)).2 := by
  have row := (table.records.rows i.toNat hi).1
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at row
  have h := sizes _ row.index
  have upper := (cellSpan_value h.1 h.2).2.2.2
  have inRec : j < recordWords mem p i := by
    simp only [recordWords, fresh, Nat.lt_irrefl, ↓reduceIte]
    omega
  have limit := record_mono (mem := mem) (p := p) (Nat.succ_le_of_lt hi)
  rw [recordStart, BitVec.ofNat_toNat, BitVec.setWidth_eq] at limit
  have inside : 8 * (recordStart mem p i.toNat + j) + 8 ≤ (legacyBytes mem p dataAt len key).size := by
    rw [legacyBytes_size]; omega
  have small := (table.bytes_size short dataAt key).2
  rw [size] at small
  exact ⟨by rw [Call.output_size, ← size]; exact inside,
    Call.cell size small inside
      ((pad.cell sizes table.records hi fresh j hj).bytes (by omega) fit)
      (cov.cell table sizes hi fresh j hj)⟩

private theorem extract_at {buf a : ByteArray} {off : Nat} (fits : off + a.size ≤ buf.size)
    (read : ∀ j < a.size, buf.get! (off + j) = a.get! j) :
    buf.extract off (off + a.size) = a := by
  have size : (buf.extract off (off + a.size)).size = a.size := by
    rw [ByteArray.size_extract, Nat.min_eq_left fits]; omega
  apply byteArray_ext_get! size
  intro j hj
  rw [size] at hj
  rw [get!_extract_ba _ _ _ _ fits (by omega)]
  exact read j hj

/-- The patch is supplied as unaligned data bytes and owner bytes from
the row. The slices used by the bank are conclusions. -/
theorem Patch.at_cells {buf : ByteArray} {start : Nat} {w : Nat → Word} {x : Patch}
    (cells : ∀ j < 11 + (x.data.size + 7) / 8, Stored buf (start + j) (w j))
    (pay : (w 9).toNat = x.lamports) (len : (w 10).toNat = x.data.size)
    (owner : ∀ k < 32, byteOfWord (w (5 + k / 8)) (k % 8) = x.owner.bytes.get! k)
    (data : ∀ k < x.data.size, byteOfWord (w (11 + k / 8)) (k % 8) = x.data.get! k) :
    x.AtBytes buf (8 * start) := by
  have space := (cells (10 + (x.data.size + 7) / 8) (by omega)).1
  have fits : 8 * start + 88 + x.data.size ≤ buf.size := by omega
  refine ⟨?_, ?_, fits, ?_, ?_⟩
  · change loadLE buf (8 * start + 72) 8 = _
    rw [show 8 * start + 72 = 8 * (start + 9) by omega]
    exact (cells 9 (by omega)).2.2.trans pay
  · change loadLE buf (8 * start + 80) 8 = _
    rw [show 8 * start + 80 = 8 * (start + 10) by omega]
    exact (cells 10 (by omega)).2.2.trans len
  · apply extract_at fits
    intro k hk
    rw [show 8 * start + 88 + k = 8 * (start + (11 + k / 8)) + k % 8 by omega]
    exact ((cells _ (by omega)).2.1 _ (by omega)).trans (data k hk)
  · change buf.extract (8 * start + 40) (8 * start + 40 + 32) = _
    rw [← Pubkey.size_eq x.owner]
    apply extract_at (by rw [Pubkey.size_eq]; omega)
    intro k hk
    rw [Pubkey.size_eq] at hk
    rw [show 8 * start + 40 + k = 8 * (start + (5 + k / 8)) + k % 8 by omega]
    exact ((cells _ (by omega)).2.1 _ (by omega)).trans (owner k hk)

#assert_std_axioms fresh_cell Patch.at_cells

end SolanaLift.SolanaSquared.SbpfGeneral
