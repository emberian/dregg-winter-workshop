-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.CycleTranscriptCheck

/-! # What a key's squeeze check states of its draws

The twin of `PanZk.Zkvm.CycleTranscriptCheck` for `SqueezeCheckSpec` (`transcript_tape.rs`; `KeyWeight.sqWeight`): the
unified argument checks one identity whose monomial `mono o` stands for offset `o` of the squeezed stream. Both of its
sums are on one side: the rate words the spec's call runs put at `o` (`tapeAt`) and the destination words its spans put
there (`dstAt`). A table on which it holds as a polynomial has, at every offset, the xor of the two zero: `SqCoeffs`.
That is the unified argument's to give (as `Piece.Linked` is for links), not proved here. `sqWf` is what the spec's
validation checks, as a function a key can be evaluated on: no offset has two rate words or two destinations, and every
destination's offset has a rate word. `dst_eq`: then each destination word is the rate word at its offset. -/
namespace PanZk.Zkvm.CycleSqueezeCheck

open PanZk.Zkvm.KeyWeight (Layout Squeeze CallRun DstSpan)
open PanZk.Zkvm.CycleTranscriptCheck (xorAll pick pick_nil xorAll_pick)
set_option autoImplicit false

/-- The first word of the Keccak segment's outputs (`sqWeight`'s `output`). -/
def out (L : Layout) (q : Squeeze) : Nat := (L.seg q.keccakSeg).offset / 64 + 2 ^ (L.seg q.keccakSeg).vars / 64 / 2

/-- The table word of rate word `j` of element `i` of a call run. -/
def runWord (L : Layout) (q : Squeeze) (r : CallRun) (i j : Nat) : Nat := out L q + 32 * (r.pStart + i * r.pStride) + j

/-- The table word of word `j` of element `i` of a destination span. -/
def dstWord (L : Layout) (d : DstSpan) (i j : Nat) : Nat := L.wordStart d.seg + d.base + i * d.strideWords + j

/-- The rate words the spec puts at offset `o` of the squeezed stream. -/
def tapeAt (L : Layout) (q : Squeeze) (tbl : Nat → UInt64) (o : Nat) : List UInt64 :=
  q.runs.flatMap fun r => (List.range r.count).flatMap fun i => (List.range r.used).filterMap fun j =>
    if r.offset + i * r.used + j = o then some (tbl (runWord L q r i j)) else none

/-- The destination words the spec puts at offset `o`. -/
def dstAt (L : Layout) (q : Squeeze) (tbl : Nat → UInt64) (o : Nat) : List UInt64 :=
  q.spans.flatMap fun d => (List.range d.count).flatMap fun i => (List.range d.elemWords).filterMap fun j =>
    if d.offset + i * d.stride + j = o then some (tbl (dstWord L d i j)) else none

/-- **The squeeze identity, monomial by monomial**, on the table `tbl`. -/
def SqCoeffs (L : Layout) (q : Squeeze) (tbl : Nat → UInt64) : Prop :=
  ∀ o, xorAll (tapeAt L q tbl o) ^^^ xorAll (dstAt L q tbl o) = 0

/-- The offsets the call runs occupy, and those the destinations occupy. -/
def tapeOffsets (q : Squeeze) : List Nat :=
  q.runs.flatMap fun r => (List.range r.count).flatMap fun i => (List.range r.used).map fun j => r.offset + i * r.used + j

def dstOffsets (q : Squeeze) : List Nat :=
  q.spans.flatMap fun d => (List.range d.count).flatMap fun i => (List.range d.elemWords).map fun j =>
    d.offset + i * d.stride + j

/-- **A well-formed spec**: no offset has two rate words or two destinations, and every destination's offset has a
rate word. -/
def sqWf (q : Squeeze) : Bool :=
  decide (tapeOffsets q).Nodup && decide (dstOffsets q).Nodup && (dstOffsets q).all fun o => decide (o ∈ tapeOffsets q)

/-! ## Both sums as lists of offset-tagged words -/

/-- The rate words of the call runs, each with its offset in the squeezed stream. -/
def tapeSources (L : Layout) (q : Squeeze) (tbl : Nat → UInt64) : List (Nat × UInt64) :=
  q.runs.flatMap fun r => (List.range r.count).flatMap fun i => (List.range r.used).map fun j =>
    (r.offset + i * r.used + j, tbl (runWord L q r i j))

/-- The destination words of the spans, each with its offset in the squeezed stream. -/
def dstSources (L : Layout) (q : Squeeze) (tbl : Nat → UInt64) : List (Nat × UInt64) :=
  q.spans.flatMap fun d => (List.range d.count).flatMap fun i => (List.range d.elemWords).map fun j =>
    (d.offset + i * d.stride + j, tbl (dstWord L d i j))

theorem tapeSources_at (L : Layout) (q : Squeeze) (tbl : Nat → UInt64) (o : Nat) :
    (tapeSources L q tbl).filterMap (pick o) = tapeAt L q tbl o := by
  simp only [tapeSources, tapeAt, List.filterMap_flatMap, List.filterMap_map, Function.comp_def, pick]

theorem dstSources_at (L : Layout) (q : Squeeze) (tbl : Nat → UInt64) (o : Nat) :
    (dstSources L q tbl).filterMap (pick o) = dstAt L q tbl o := by
  simp only [dstSources, dstAt, List.filterMap_flatMap, List.filterMap_map, Function.comp_def, pick]

theorem tapeSources_fst (L : Layout) (q : Squeeze) (tbl : Nat → UInt64) :
    (tapeSources L q tbl).map Prod.fst = tapeOffsets q := by
  simp only [tapeSources, tapeOffsets, List.map_flatMap, List.map_map, Function.comp_def]

theorem dstSources_fst (L : Layout) (q : Squeeze) (tbl : Nat → UInt64) :
    (dstSources L q tbl).map Prod.fst = dstOffsets q := by
  simp only [dstSources, dstOffsets, List.map_flatMap, List.map_map, Function.comp_def]

/-- No rate word at offset `o`: the call runs put nothing there. -/
theorem tapeAt_nil (L : Layout) (q : Squeeze) (tbl : Nat → UInt64) (o : Nat) (h : o ∉ tapeOffsets q) :
    tapeAt L q tbl o = [] := by
  rw [← tapeSources_at]
  exact pick_nil _ _ (by rw [tapeSources_fst]; exact h)

/-- No destination at offset `o`: the spans put nothing there. -/
theorem dstAt_nil (L : Layout) (q : Squeeze) (tbl : Nat → UInt64) (o : Nat) (h : o ∉ dstOffsets q) :
    dstAt L q tbl o = [] := by
  rw [← dstSources_at]
  exact pick_nil _ _ (by rw [dstSources_fst]; exact h)

/-- **Each destination word is the rate word at its offset.** -/
theorem dst_eq (L : Layout) (q : Squeeze) (tbl : Nat → UInt64) (hc : SqCoeffs L q tbl) (hw : sqWf q = true)
    (d : DstSpan) (hd : d ∈ q.spans) (i j : Nat) (hi : i < d.count) (hj : j < d.elemWords)
    (r : CallRun) (hr : r ∈ q.runs) (i' j' : Nat) (hi' : i' < r.count) (hj' : j' < r.used)
    (ho : d.offset + i * d.stride + j = r.offset + i' * r.used + j') :
    tbl (dstWord L d i j) = tbl (runWord L q r i' j') := by
  simp only [sqWf, Bool.and_eq_true, decide_eq_true_eq] at hw
  have hdst : xorAll (dstAt L q tbl (d.offset + i * d.stride + j)) = tbl (dstWord L d i j) := by
    rw [← dstSources_at]
    refine xorAll_pick _ (by rw [dstSources_fst]; exact hw.1.2) _ _ ?_
    exact List.mem_flatMap.2 ⟨d, hd, List.mem_flatMap.2 ⟨i, List.mem_range.2 hi,
      List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩⟩⟩
  have hrun : xorAll (tapeAt L q tbl (d.offset + i * d.stride + j)) = tbl (runWord L q r i' j') := by
    rw [← tapeSources_at]
    refine xorAll_pick _ (by rw [tapeSources_fst]; exact hw.1.1) _ _ ?_
    exact List.mem_flatMap.2 ⟨r, hr, List.mem_flatMap.2 ⟨i', List.mem_range.2 hi',
      List.mem_map.2 ⟨j', List.mem_range.2 hj', by rw [ho]⟩⟩⟩
  have h := hc (d.offset + i * d.stride + j)
  rw [hdst, hrun] at h
  exact (UInt64.xor_eq_zero_iff.1 h).symm

/-! ## The premises have an instance

One call that squeezes two rate words into one destination of two words: the spec is well formed and a table whose
destination holds the rate words meets its identity, so `dst_eq` applies to something. These are examples, not theorems:
a table of one's own choosing meets `SqCoeffs`, and at a real key `SqCoeffs` is the unified argument's to give, which the
statement audit should go on reporting. -/

/-- A Keccak segment of 128 words (outputs from word 64) and a destination segment from word 128. -/
def pairLayout : Layout := ⟨14, [⟨13, 0⟩, ⟨13, 8192⟩]⟩

/-- Call 0's first two rate words at offsets 0 and 1, read by one destination of two words. -/
def pairSpec : Squeeze :=
  { keccakSeg := 0
    runs := [{ pStart := 0, pStride := 1, count := 1, used := 2, offset := 0 }]
    spans := [{ offset := 0, stride := 2, seg := 1, base := 0, strideWords := 2, count := 1, elemWords := 2 }] }

/-- Call 0's output words 64 and 65, and the same two words at the destination's 128 and 129. -/
def pairTable (i : Nat) : UInt64 := if i = 64 ∨ i = 128 then 7 else if i = 65 ∨ i = 129 then 9 else 0

example : sqWf pairSpec = true := by decide

example : SqCoeffs pairLayout pairSpec pairTable := by
  intro o
  match o with
  | 0 => decide
  | 1 => decide
  | o + 2 =>
    have ht : tapeOffsets pairSpec = [0, 1] := by decide
    have hd : dstOffsets pairSpec = [0, 1] := by decide
    have hn : o + 2 ∉ [0, 1] := by
      intro h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      omega
    rw [tapeAt_nil _ _ _ _ (by rw [ht]; exact hn), dstAt_nil _ _ _ _ (by rw [hd]; exact hn)]
    decide

#assert_std_axioms dst_eq

end PanZk.Zkvm.CycleSqueezeCheck
