-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.DirectoryWebAttestedChild.Challenge
import PanZk.Zkvm.DirectoryWebAttestedChild.Readers

/-! # Opening the JSON value commitment

The directory has ten words of room. Nine words after the length
cover all 66 bytes of the quoted string. No unexamined suffix remains.
-/

namespace PanZk.Zkvm.SolanaSquared.DirectoryWebChild
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.DirectoryWebAttested (challengeRaw)
open PanZk.Zkvm.MlDsaBook (wd wordByte arrBytes arrBytes_length)
open PanZk.WitnessedCall (Bytes ByteRange ofU8 leWords)
open PanZk.WitnessedCall.Text (byteOf)
open PanZk.WitnessedCall.RecordBook (byteOf_ofNat_leNat leWords_length)

set_option autoImplicit false

private theorem unpack (b : Bytes) (range : ByteRange b) (n i : Nat) (hi : i < 8*n) :
    byteOf ((leWords n b).getD (i/8) 0#64) (i%8) = b.getD i 0 := by
  induction n generalizing i b with
  | zero => omega
  | succ n ih =>
    rw [leWords]
    by_cases lt : i < 8
    · rw [Nat.div_eq_of_lt lt, List.getD_cons_zero, Nat.mod_eq_of_lt lt,
        byteOf_ofNat_leNat _ (fun x h => range x (List.mem_of_mem_take h)) (List.length_take_le ..)]
      rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt lt, List.getD_eq_getElem?_getD]
    · rw [show i/8 = (i-8)/8 + 1 by omega, List.getD_cons_succ,
        show i%8 = (i-8)%8 by omega, ih _ (fun x h => range x (List.mem_of_mem_drop h)) _ (by omega)]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, show 8 + (i-8) = i by omega]

def valueBlock (w : Word) : Dg := ⟨w, 0#64, 0#64, 0#64⟩
def jsonBlocks (raw : Bytes) : List Dg :=
  valueBlock 66#64 :: (valueWords raw 9).map valueBlock

variable {mem : Heap} {sp : SpongeRel} {H : Comp} {Q : Asked} {pre cfg : Dg}
  {ret : Word} {v : WebVals}

/-- A JSON reader producing the word chain at its designated cell has
produced exactly the challenge for this statement, or compression broke
on the queried blocks. -/
theorem WebEntryFacts.value_eq (f : WebEntryFacts sp H Q mem pre cfg ret v)
    {raw : Bytes} (len : raw.length = 66) (range : ByteRange raw)
    (digest : recAt mem (w64 cWebWords) = chain H (jsonBlocks raw))
    (asked : ChainIn H Q Dg.zero (jsonBlocks raw)) :
    Book.Broken H Q ∨ raw = challengeRaw v.stmt := by
  by_cases nb : Book.Broken H Q
  · exact .inl nb
  have hd : v.blk 19 = recAt mem (w64 cWebWords) := by
    rw [WebVals.blk, f.hdr _ (by decide), f.hdr _ (by decide),
      f.hdr _ (by decide), f.hdr _ (by decide)]
    rfl
  let ws := (List.range 9).map v.vw
  have val : v.blk 19 = chain H (valueBlock 66#64 :: ws.map valueBlock) := by
    have h := f.words.1
    rw [f.acc0.1] at h
    exact h
  have hw : ChainIn H Q Dg.zero (valueBlock 66#64 :: ws.map valueBlock) := by
    have h := f.words.2
    rw [f.acc0.1] at h
    exact ⟨f.acc0.2, h⟩
  have eq := (List.cons.inj (chain_eq nb hw asked (val.symm.trans (hd.trans digest)))).2
  have words := congrArg (List.map Dg.a) eq
  have wordEq : ws = leWords 9 raw := by
    have ident : Dg.a ∘ valueBlock = id := rfl
    simp only [List.map_map, ident, List.map_id] at words
    rw [words, valueWords, len]
    exact List.take_of_length_le (by rw [leWords_length]; decide)
  right
  rw [← f.quoted]
  apply List.ext_getElem (by simp [ofU8, arrBytes_length, len])
  intro i hi _
  rw [len] at hi
  have b := unpack raw range 9 i (by omega)
  have h : i/8 < 9 := by omega
  rw [← wordEq] at b
  have get : ws.getD (i/8) 0#64 = v.vw (i/8) := by simp [ws, List.getD_eq_getElem?_getD, h]
  rw [get, f.vwAt _ (by omega), List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by omega), Option.getD_some] at b
  simp only [ofU8, arrBytes, List.getElem_map, List.getElem_range, wordByte,
    UInt8.toNat_ofNat', Nat.shiftRight_eq_div_pow]
  exact b.symm

#assert_std_axioms WebEntryFacts.value_eq
end PanZk.Zkvm.SolanaSquared.DirectoryWebChild
