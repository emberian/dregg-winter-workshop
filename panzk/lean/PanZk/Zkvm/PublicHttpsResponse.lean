-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.PublicHttpsCore
import PanZk.Zkvm.PublicHttpsRecords

/-! # A response opened in the relocated record book

The record call opens a stream in its own heap. The response tree and
HTTP reader address the outer heap. The two layouts below use the same
record and stream bytes, even when a record begins at an odd address. -/

namespace PanZk.Zkvm.SolanaSquared.PublicHttps

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.FpPcsLink (shifted)
open PanZk.Zkvm.SolanaSquared.Book (Word Comp Asked IsComp)
open PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook (ridRecord)
open PanZk.WitnessedCall (Bytes leWords appStream realPrimitives)
open PanZk.WitnessedCall.Text (streamBytes streamByte)
open PanZk.WitnessedCall.RecordBook

set_option autoImplicit false

theorem shifted_streamBytes {mem : Heap} {base p : Word} {off len : Nat} :
    streamBytes (shifted mem base) p off len = streamBytes mem (base + p) off len := by
  simp only [streamBytes, streamByte, shifted, BitVec.add_assoc]

theorem shifted_recordsAt {mem : Heap} {base p : Word} {recs : List Bytes}
    (h : RecordsAt (shifted mem base) p recs) : RecordsAt mem (base + p) recs := by
  induction recs generalizing p with
  | nil => trivial
  | cons r rs ih =>
    obtain ⟨⟨hl, hc, hb, hh, hct, htag⟩, hrest⟩ := h
    refine ⟨⟨hl, hc, hb, hh, ?_, ?_⟩, ?_⟩
    · rw [shifted_streamBytes] at hct
      simpa only [BitVec.add_assoc] using hct
    · rw [shifted_streamBytes] at htag
      simpa only [BitVec.add_assoc] using htag
    · simpa only [nextRec, BitVec.add_assoc] using ih hrest

/-- The signed list is supplied by the tree reader. Successful region 19 in the
response direction opens its prefix, through an authenticated close, to exactly
the stream at the advice pointer. The signed list can only be longer if it
contains records after that close. -/
theorem response_run_prefix {big : SemBook} {cell : Nat} (hb : HasPublicHttps big cell)
    {H : Comp} {Q : Asked} {sponge : SpongeRel} (hs : IsComp H Q sponge)
    {mem : Heap} {r : SRec} (hd : BookSem big mem sponge r)
    (hr : r.region = BitVec.ofNat 64 ridRecord) (ok : r.status = 0#64)
    (dir : r.arg1 = 0#64) {base : Word} (hc : r.carry = [base])
    (even : base.getLsbD 0 = false) {signed : List Bytes}
    (layout : RecordsAt mem (base + adviceWord (shifted mem base) r.arg0 14) signed)
    (sentinel : (mem (recordsEnd (base + adviceWord (shifted mem base) r.arg0 14) signed)).1 = 0#64) :
    let w := adviceWord (shifted mem base) r.arg0
    ∃ s opened, Secret32 s ∧ (List.range 4).map w = leWords 4 s ∧
      RecordsAt mem (base + w 14) opened ∧
      appStream realPrimitives true s 0 opened =
        some (streamBytes mem (base + w 15) 0 (w 16).toNat) ∧
      opened.length ≤ signed.length ∧ signed.take opened.length = opened := by
  have h := recordAt_sound hb hs hd hr ok
  rw [hc, dir] at h
  obtain ⟨s, hs32, hw, ⟨_, opened, ho, _, ha⟩, _⟩ := h even
  have hout := shifted_recordsAt ho
  rw [shifted_streamBytes, Nat.sub_zero] at ha
  exact ⟨s, opened, hs32, hw, hout, ha, opened_prefix_of_signed hout layout ha sentinel⟩

#assert_std_axioms shifted_streamBytes shifted_recordsAt response_run_prefix
end PanZk.Zkvm.SolanaSquared.PublicHttps
