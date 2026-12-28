-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceCommon
import PanZk.Zkvm.MlDsaBook.Sponge

/-! Region 30 absorbs 17 little-endian words at a time. The message uses
Keccak-f and suffix 1, the chain name Keccak-p[1600,12] and suffix 31.
The trace lists exactly the inputs to the twelve-round port in either case. -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.MlDsaBook (wd wd_shift getD_range)
open Dsig.Compiler.SlabKeccak (keccakFRounds keccakRounds_congr)

set_option autoImplicit false

def textOne (len : Nat) : Word := 1#64 <<< (len % 8 * 8)

/-- Drop unused bytes, including any high bytes of the word containing the suffix. -/
def textWord (inbox : Bool) (len : Nat) (words : Nat → Word) (q : Nat) : Word :=
  if q < len / 8 then words q
  else if q = len / 8 then
    (words q &&& (textOne len - 1#64)) ^^^
      ((if inbox then 1#64 else 31#64) <<< (len % 8 * 8))
  else 0#64

def textBlock (inbox : Bool) (len : Nat) (words : Nat → Word) : List Word :=
  let ws := (List.range 17).map (textWord inbox len words)
  ws.set 16 (ws.getD 16 0#64 ^^^ (if len < 136 then 0x8000000000000000#64 else 0#64))

def textMix (block st : List Word) : List Word :=
  (List.range 25).map fun i => block.getD i 0#64 ^^^ st.getD i 0#64

def textPort (inbox : Bool) (x : List Word) : List Word :=
  if inbox then (List.range 25).map (keccakFRounds 12 fun j => x.getD j 0#64)
  else x

def textPerm (inbox : Bool) (x : List Word) : List Word :=
  if inbox then k24List x else p12List x

theorem textPort_perm (inbox : Bool) (x : List Word) :
    p12List (textPort inbox x) = textPerm inbox x := by
  cases inbox
  · rfl
  simp only [textPort, textPerm, ↓reduceIte, p12List, k24List]
  apply List.map_congr_left
  intro i hi
  rw [← MlDsaBook.halves_are_keccak]
  exact keccakRounds_congr (fun j hj => getD_range 25 _ hj) 12 i (List.mem_range.mp hi)

/-- A full block always has a successor, even with zero bytes remaining.
The first component is the final state and the second is the sequence of port inputs. -/
def textRun (inbox : Bool) (words : Nat → Word) (len : Nat) (st : List Word) :
    List Word × List (List Word) :=
  let x := textMix (textBlock inbox len words) st
  let y := textPerm inbox x
  let ask := textPort inbox x
  if len < 136 then (y, [ask])
  else
    let r := textRun inbox (fun i => words (17 + i)) (len - 136) y
    (r.1, ask :: r.2)
termination_by len

theorem textRun_count (inbox : Bool) (words : Nat → Word) (len : Nat) (st : List Word) :
    (textRun inbox words len st).2.length = len / 136 + 1 := by
  rw [textRun]
  dsimp only
  split
  · simp only [List.length_singleton]; omega
  · rw [List.length_cons, textRun_count]
    omega
termination_by len

/-- A fresh block of padding, including when the original length was zero. -/
theorem textBlock_zero (inbox : Bool) (words : Nat → Word) :
    textBlock inbox 0 words =
      (if inbox then 1#64 else 31#64) :: List.replicate 15 0#64 ++ [0x8000000000000000#64] := by
  have h : textWord inbox 0 words = fun q => if q = 0 then
      (if inbox then 1#64 else 31#64) else 0#64 := by
    funext q
    simp [textWord, textOne]
  unfold textBlock
  rw [h]
  cases inbox <;> rfl

/-- At 135 bytes the suffix and the final high bit are in the same byte. -/
theorem textBlock_135 (inbox : Bool) (words : Nat → Word) :
    (textBlock inbox 135 words).getD 16 0#64 =
      (words 16 &&& 0x00ffffffffffffff#64) ^^^
        (if inbox then 0x8100000000000000#64 else 0x9f00000000000000#64) := by
  change (textWord inbox 135 words 16 ^^^ 0x8000000000000000#64) = _
  unfold textWord
  rw [ite_eq_right (by decide), ite_eq_left (by decide), BitVec.xor_assoc]
  cases inbox <;> rfl

/-- A 136-byte block contains no padding. Its successor carries the suffix. -/
theorem textBlock_full (inbox : Bool) {len : Nat} (h : 136 ≤ len) (words : Nat → Word) :
    textBlock inbox len words = (List.range 17).map words := by
  have he : (List.range 17).map (textWord inbox len words) = (List.range 17).map words := by
    apply List.map_congr_left
    intro i hi
    have := List.mem_range.mp hi
    exact ite_eq_left (by omega)
  unfold textBlock
  dsimp only
  rw [he, ite_eq_right (by omega), BitVec.xor_zero, MlDsaBook.getD_range 17 _ (by decide)]
  rfl

def textWords (mem : Heap) (p : Word) (half : Bool) (i : Nat) : Word :=
  wd mem p (i + if half then 1 else 0)

theorem textWords_next (mem : Heap) (p : Word) (half : Bool) :
    textWords mem (p + 8#64 + (if half then 1#64 else 0#64)) (!half) =
      fun i => textWords mem p half (17 + i) := by
  funext i
  unfold textWords
  rw [BitVec.add_assoc]
  cases half
  · change wd mem (p + w64 8) (i + 1) = wd mem p (17 + i + 0)
    rw [wd_shift]; congr 1; omega
  · change wd mem (p + w64 9) (i + 0) = wd mem p (17 + i + 1)
    rw [wd_shift]; congr 1; omega

def TextResult (sponge : SpongeRel) (r : List Word × List (List Word)) (a b : Dg) : Prop :=
  a = headDgOf r.1 ∧ b = headDgOf (r.1.drop 4) ∧
    ∀ s ∈ r.2, s.length = 25 ∧ sponge (s ++ p12List s)

/-- The caller establishes the position of the suffix once. Subtracting
136 preserves this carry for every later block. -/
def TextOk (mem : Heap) (sponge : SpongeRel) : RegionPost := fun p len cs ret =>
  ∀ (st : List Word) (half inbox : Word), st.length = 25 →
    cs = st ++ [half, textOne len.toNat, inbox] →
    TextResult sponge
      (textRun (inbox.getLsbD 0) (textWords mem p (half.getLsbD 0)) len.toNat st)
      (recAt mem (mem ret).1) (recAt mem (mem ret).2)

/-- Both digest records from the zero state, with all permutation queries. -/
def DigestOk (mem : Heap) (sponge : SpongeRel) (inbox p len : Word) (a b : Dg) : Prop :=
  TextResult sponge
    (textRun (inbox.getLsbD 0) (wd mem p) len.toNat (List.replicate 25 0#64)) a b

#assert_std_axioms textPort_perm textRun_count textBlock_zero textBlock_135 textBlock_full textWords_next
  TextOk DigestOk

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
