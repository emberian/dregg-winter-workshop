-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceCalls
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceInputSound
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceInputTail
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceInputLegacy
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceInputPacked

/-! The input fields and calls retained by runOne give the table, tail,
dictionary digest and counter for the same heap. -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SbpfSparseSound (rowChain rowBlocks)

set_option autoImplicit false

variable {mem : Heap} {sponge : SpongeRel} {H : Comp} {Q : Asked}
  {p msg n nacc segs endPos lastWords len dataAt : Word} {key : Dg}

private theorem places_index (n : Word) (upper : n.toNat < 128) :
    let i := (n <<< 5) + 46#64
    i >>> 3 = (n <<< 2) + 5#64 ∧ i.toNat % 8 * 8 = 32+16 := by
  have val : ((n <<< 5) + 46#64).toNat = n.toNat * 32 + 46 := by
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
    omega
  constructor
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, val, Nat.shiftRight_eq_div_pow, BitVec.toNat_add,
      BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
    omega
  · rw [val]
    exact (show ∀ m : Nat, (m*32+46)%8*8 = 32+16 by intro m; omega) _

private theorem places_read (mem : Heap) (msg i w : Word) (ix : i >>> 3 = w)
    (bit : i.toNat % 8 * 8 = 32+16) :
    byteAtSpec mem msg i = (wordAtSpec mem msg w >>> 32 >>> 16) &&& 255#64 := by
  rw [byteAtSpec, byteShrSpec, ix, bit, BitVec.shiftRight_add]

theorem places_of_posted (hm : msg = inputMsg mem p) (count : n = keyCount mem msg)
    (upper : n.toNat < 128)
    (accounts : nacc = (wordAtSpec mem msg ((n <<< 2) + 5#64) >>> 32 >>> 16) &&& 255#64) :
    places mem p = nacc := by
  have back (x : Word) : (x + 47#64) + 0xffffffffffffffff#64 = x + 46#64 := by
    rw [BitVec.add_assoc]
    exact congrArg (x + ·) (by decide : 47#64 + 0xffffffffffffffff#64 = 46#64)
  have pair := places_index n upper
  simp only [places, ← hm, ← count, indicesAtSpec, back]
  exact (places_read mem msg _ _ pair.1 pair.2).trans accounts.symm

theorem inputLength_small {x y : Word} (bx : x.toNat < 256)
    (by' : 128 ≤ x.toNat → y.toNat < 128)
    (eq : len = if 128 ≤ x.toNat then (x &&& 127#64) ^^^ (y <<< 7) else x) :
    len.toNat < 2^32 := by
  rw [eq]
  split
  · rename_i h
    have := by' h
    rw [BitVec.toNat_xor, BitVec.toNat_and, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    exact Nat.xor_lt_two_pow (Nat.and_lt_two_pow _ (by decide)) (by omega)
  · exact Nat.lt_trans bx (by decide)

theorem InputTable.of_calls
    (num : places mem p = nacc) (bound : nacc.toNat < 128) (small : len.toNat < 2^32)
    (firstSeg : heapWords mem segs 2 = [0#64, 1#64, 0#64, nacc])
    (positions : if nacc = 0#64 then endPos = 1#64 else
      Called mem sponge 32 0#64 p [1#64, segs + 2#64] endPos)
    (lastSeg : heapWords mem (segs + (nacc <<< 1) + 2#64) 2 =
      [endPos, BitVec.ofNat 64 (2^29), (((len + 39#64) >>> 3) + 1#64) ^^^ BitVec.ofNat 64 (2^32), lastWords]) :
    InputTable mem p segs endPos lastWords len := by
  have layout : RecordLayout mem p segs endPos := by
    apply recordLayout_of_position (by rwa [num])
    rw [num]
    split at positions <;> rename_i h
    · rw [ite_eq_left h]; exact positions
    · rw [ite_eq_right h]
      exact positions.use (provides_position.restrict (fun _ hc => hc.1)) rfl
  have ptr : recordPtr segs nacc.toNat = segs + (nacc <<< 1) + 2#64 := by
    have shift : BitVec.ofNat 64 (2*nacc.toNat) = nacc <<< 1 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm]
    rw [recordPtr, BitVec.ofNat_add, shift, BitVec.add_assoc]
  refine ⟨layout, ?_, ?_, small⟩
  · rw [num]
    exact segmentAt_of_heapWords firstSeg
  · rw [num, ptr]
    exact segmentAt_of_heapWords lastSeg

theorem TailChecked.of_call (hm : msg = inputMsg mem p) (length : (mem lastWords).1 = len)
    (calls : ∃ r, Called mem sponge 35 0#64 msg ([lastWords + 1#64, dataAt, len] ++ key.words) r) :
    TailChecked mem p lastWords dataAt len key := by
  obtain ⟨r, call⟩ := calls
  subst msg
  exact ⟨length, r, call.use (provides_tail.restrict (fun _ hc => hc.1)) rfl⟩

theorem TouchResult.of_calls {dict changes : Word} {root : Dg} (hs : IsComp H Q sponge)
    (calls : if n = 0#64 then root = Dg.zero ∧ changes = 0#64 else
      ∃ r, Called mem sponge 26 0#64 n ([dict, segs] ++ Dg.zero.words ++ [0#64]) r ∧
        root = recAt mem (mem r).1 ∧ changes = (mem r).2) :
    TouchResult H Q mem dict segs n changes ∧
    dgToDig root = rowChain (compToH H) 0 (dgToDig Dg.zero) (dictRowsFrom mem dict 0 n.toNat) ∧
    (∀ b ∈ rowBlocks (compToH H) 0 (dgToDig Dg.zero) (dictRowsFrom mem dict 0 n.toNat),
      Q (digToDg b.1) (digToDg b.2)) := by
  unfold TouchResult
  split at calls <;> rename_i h
  · rw [ite_eq_left h, calls.1, h]
    exact ⟨calls.2, rfl, by simp [dictRowsFrom, rowBlocks]⟩
  · rw [ite_eq_right h]
    obtain ⟨r, call, rootEq, ch⟩ := calls
    have ok := call.use ((provides_touches hs).restrict (fun _ hc => hc.1)) rfl
    have pos : 0 < n.toNat := Nat.pos_of_ne_zero fun e => h (BitVec.eq_of_toNat_eq e)
    have result : TouchSummary H Q mem segs 0 Dg.zero 0#64 r (dictRowsFrom mem dict 0 n.toNat) :=
      ok pos
    rw [rootEq]
    exact ⟨⟨r, ok, ch.symm⟩, result.1, result.2.1⟩

#assert_std_axioms places_of_posted inputLength_small InputTable.of_calls
  TailChecked.of_call TouchResult.of_calls

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
