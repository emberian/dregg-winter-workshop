-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceInputBounds
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceInputPadding

/-! Every dictionary row starts with the actual bytes of the projected
legacy input, zero-extended through the last word. Other memory starts at
zero. Account changes are counted in logical cells, once per key. -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

variable {mem : Heap} {H : Comp} {Q : Asked} {Program Curve : RegionPost}
  {p keyPtr dataAt len : Word} {rows : List AccountRow} {key : Dg}

private theorem trailing_byte (msg : Word) (j k : Nat)
    (small : len.toNat < 2^32) (hk : k < 8) (lt : 8*j < len.toNat+32)
    (ge : len.toNat+32 ≤ 8*j+k) :
    inputByte (tailWord mem msg dataAt len key (w64 j)) k = 0#8 := by
  have low : (w64 j <<< 3).toNat = 8*j := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, w64_toNat (by omega)]
    omega
  have ord : w64 j - (len >>> 3) = 4#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      w64_toNat (by omega), BitVec.toNat_ofNat]
    omega
  simp only [tailWord, low, show ¬ 8*j < len.toNat by omega, ↓reduceIte, BitVec.zero_xor, ord]
  rw [BitVec.xor_comm, byteShrSpec, byteShlSpec, inputByte_complement, ← BitVec.shiftRight_add,
    show 8+(7-len.toNat%8)*8 = 64-8*(len.toNat%8) by omega, Nat.mul_comm (len.toNat%8) 8,
    inputByte_join _ _ (len.toNat%8) k (by omega) hk, ite_eq_right (by omega)]
  exact inputByte_zero _

private theorem start_le (mem : Heap) (p : Word) {m n : Nat} (le : m ≤ n) :
    recordStart mem p m ≤ recordStart mem p n := by
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [recordStart]; omega

theorem LegacyWord.padded {pos : Nat} {w : Word} (h : LegacyWord mem p dataAt len key pos w)
    (small : len.toNat < 2^32) (fit : dataAt.toNat + len.toNat < 2^64)
    (k : Nat) (hk : k < 8) :
    let buf := legacyBytes mem p dataAt len key
    inputByte w k = if 8*pos+k < buf.size then (buf.get! (8*pos+k)).toBitVec else 0#8 := by
  dsimp only
  split
  · rename_i lt
    exact (h.bytes small fit k hk lt).symm
  · rename_i ge
    rw [legacyBytes_size] at ge
    cases h with
    | head => omega
    | record i j hi hj =>
      have b := start_le mem p (show i+1 ≤ (places mem p).toNat from hi)
      rw [recordStart] at b
      omega
    | tail j lt =>
      cases j with
      | zero => omega
      | succ j =>
        exact trailing_byte (mem := mem) (key := key) (dataAt := dataAt)
          (inputMsg mem p) j k small hk (by omega) (by omega)

theorem AccountSequence.serialized {base end_ lastWords dict n changes machine ret : Word}
    {sponge : SpongeRel}
    (s : AccountSequence H Q mem Program Curve p keyPtr rows)
    (count : changes = w64 (rows.map (AccountRow.changed mem)).sum)
    (touched : TouchResult H Q mem dict base n changes)
    (table : InputTable mem p base end_ lastWords len)
    (tr : TailChecked mem p lastWords dataAt len key)
    (run : SparseLifted mem sponge machine ret) (hs : IsComp H Q sponge)
    (hd : dict = machine + (mem (machine + 9#64)).2) (hn : n = (mem (machine + 9#64)).1)
    (inputLen : (mem (machine + 20#64)).2 = (end_ <<< 3) + (len + 40#64))
    (short : len.toNat < 2^17) (fit : dataAt.toNat + len.toNat < 2^64) :
    let touchedRows := dictRowsFrom mem dict 0 n.toNat
    let buf := legacyBytes mem p dataAt len key
    buf.size = (mem (machine + 20#64)).2.toNat ∧ buf.size < 2^32 ∧
    InputCoverage mem p base touchedRows ∧ changes.toNat = (differences mem p).length ∧
    ∀ t ∈ touchedRows, if isInputWord t then
      ∀ k < 8, inputByte t.before k =
        if 8*(wordPosition t).toNat+k < buf.size then
          (buf.get! (8*(wordPosition t).toNat+k)).toBitVec else 0#8
      else t.before = 0#64 := by
  obtain ⟨size, bound⟩ := table.bytes_size short dataAt key
  obtain ⟨cov, changesEq, before⟩ := s.input count touched table tr run hs hd hn inputLen
  refine ⟨by rw [inputLen]; exact size, bound, cov, changesEq, ?_⟩
  intro t ht
  have v := before t ht
  split at v <;> rename_i h
  · rw [ite_eq_left h]
    exact v.padded table.small fit
  · rw [ite_eq_right h]
    exact v

#assert_std_axioms LegacyWord.padded AccountSequence.serialized

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
