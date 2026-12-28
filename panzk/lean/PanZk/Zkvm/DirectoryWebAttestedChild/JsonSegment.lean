-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.DirectoryWebAttestedChild.JsonKey
import PanZk.Zkvm.PublicHttpsJsonStack

/-! # Segment header and four key words read by the very same scanner edge -/

namespace PanZk.Zkvm.SolanaSquared.DirectoryWebChild

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book (Word DW Comp Asked IsComp)
open PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook
open PanZk.WitnessedCall.Text (streamByte streamBytes)
open PanZk.Zkvm.SolanaSquared.PublicHttps
open PanZk.Zkvm.SolanaSquared.PublicHttps.Json
open PanZk.WitnessedCall (Bytes jsonLex ser)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

variable {cell : Nat} {m : Heap} {sp : SpongeRel} {V : Val} {x y : SRec}

variable {key seen : Bytes} {big : SemBook} {H : Comp} {Q : Asked}

structure SegmentRead (m : Heap) (x : SRec) (V : Val) : Prop where
  has : bit V 240 = true
  header : (V 246, V 247) = m (cur x 5)
  block : (⟨⟨251⟩,⟨252⟩,⟨255⟩,⟨256⟩⟩ : DW).v V = keyBlock m (cur x 5)

theorem readSegment (w : Wiring cell m sp x y V)
    (md : cur x 4 = 0#64) (len : cur x 6 = 1#64) : SegmentRead m x V := by
  have i4 : V 6 = cur x 4 := w.carry 4 (by decide)
  have i5 : V 7 = cur x 5 := w.carry 5 (by decide)
  have i6 : V 8 = cur x 6 := w.carry 6 (by decide)
  have h240 :
      bit V 240 = decide ((V 6).toNat < (V 8).toNat) ∧
      V 241 = V 6 <<< 1 ∧
      V 242 = V 241 + V 6 ∧
      V 243 = V 7 + V 242 ∧
      bit V 244 = (bit V 35 && bit V 240) ∧
      bit V 245 = (bit V 24 && bit V 244) ∧
      (bit V 245 = true → (V 246, V 247) = m (V 243)) ∧
      V 248 = 1#64 ∧
      V 249 = V 243 + V 248 ∧
      bit V 250 = (bit V 24 && bit V 244) ∧
      (bit V 250 = true → (V 251, V 252) = m (V 249)) ∧
      V 253 = 1#64 ∧
      V 254 = V 249 + V 253 ∧
      (bit V 250 = true → (V 255, V 256) = m (V 254)) ∧ True :=
    ((w.source.drop 215).take 14).equations
  obtain ⟨e240, e241, e242, e243, e244, e245, e246, e248, e249, e250, e251, e253, e254, e255, _⟩ := h240
  have seg : bit V 240 = true := by rw [e240, i4, md, i6, len]; rfl
  have addr : V 243 = cur x 5 := by simp [e243, i5, e242, e241, i4, md]
  have enabled : bit V 244 = true := by rw [e244, w.live, seg]; rfl
  have head := e246 (by rw [e245, w.guard, enabled]; rfl)
  rw [addr] at head
  have on' : bit V 250 = true := by rw [e250, w.guard, enabled]; rfl
  have first := e251 on'
  have last := e255 on'
  rw [e249, e248, addr] at first
  rw [e254, e253, e249, e248, addr] at last
  refine ⟨seg, head, ?_⟩
  dsimp only [keyBlock]
  rw [← first, ← last]
  rfl

theorem selectedByte (w : Wiring cell m sp x y V) (seg : SegAt m (cur x 5) (.key key))
    (read : SegmentRead m x V) (cursor : (cur x 7).toNat = seen.length) :
    seen.length < key.length → (V 276).toNat = key.getD seen.length 0 := by
  let d : DW := ⟨⟨251⟩,⟨252⟩,⟨255⟩,⟨256⟩⟩
  let f := readBlockByte d ⟨9⟩
  have s : Slice m sp V 257 (runSem f ⟨24⟩ 257).2.2 := (w.source.drop 229).take 20
  have ix : (V 9).toNat = seen.length := (congrArg BitVec.toNat (w.carry 7 (by decide))).trans cursor
  have size : (m (cur x 5)).2.toNat = key.length := by
    have bound := seg.1
    rw [seg.2.2.1]
    exact Nat.mod_eq_of_lt (by omega)
  rw [← ix, ← size]
  refine (s.read (f := f) (g := ⟨24⟩) (P := fun u n => 257 ≤ n ∧ u.id < n ∧
    ((V 9).toNat < (m (cur x 5)).2.toNat →
      (V u.id).toNat = key.getD (V 9).toNat 0)) (by decide) ?_).2.2
  intro es
  change SemBWP _ _ _ _ _ (bit V 24) _ _ _ _
  rw [w.guard]
  exact keySelect_bwp (d := d) (i := ⟨9⟩) seg ⟨by decide, by decide, by decide, by decide⟩ (by decide) read.block

/-- For this one-key path an array element can never advance a segment.
A key close can advance only at depth one, from a zero match depth. -/
theorem matchScope (w : Wiring cell m sp x y V) (seg : SegAt m (cur x 5) (.key key))
    (len : cur x 6 = 1#64) (md : cur x 4 = 0#64 ∨ cur x 4 = 1#64) :
    bit V 370 = false ∧ (bit V 435 = true → cur x 4 = 0#64 ∧ cur x 3 = 1#64) := by
  obtain ⟨_,_,one,two,_⟩ := w.literals
  have i3 : V 5 = cur x 3 := w.carry 3 (by decide)
  have i4 : V 6 = cur x 4 := w.carry 4 (by decide)
  have i6 : V 8 = cur x 6 := w.carry 6 (by decide)
  have h240 :
      bit V 240 = decide ((V 6).toNat < (V 8).toNat) ∧ True :=
    ((w.source.drop 215).take 1).equations
  obtain ⟨e240, _⟩ := h240
  have h361 :
      V 361 = V 6 + V 26 ∧
      V 362 = V 5 ^^^ V 361 ∧
      bit V 363 = decide (V 362 = 0#64) ∧
      bit V 364 = (bit V 363 && bit V 240) ∧
      V 365 = V 246 ^^^ V 27 ∧
      bit V 366 = decide (V 365 = 0#64) ∧
      bit V 367 = (bit V 364 && bit V 366) ∧
      V 368 = V 287 ^^^ V 247 ∧
      bit V 369 = decide (V 368 = 0#64) ∧
      bit V 370 = (bit V 367 && bit V 369) ∧ True :=
    ((w.source.drop 338).take 10).equations
  obtain ⟨e361, e362, e363, e364, e365, e366, e367, e368, e369, e370, _⟩ := h361
  have h433 :
      bit V 433 = (bit V 240 && bit V 432) ∧
      bit V 434 = (bit V 363 && bit V 433) ∧
      bit V 435 = (bit V 430 && bit V 434) ∧ True :=
    ((w.source.drop 413).take 3).equations
  obtain ⟨e433, e434, e435, _⟩ := h433
  have scope : bit V 364 = (decide (cur x 3 = cur x 4 + 1#64) && bit V 240) := by
    simp only [e364, e363, e362, e361, i3, i4, one, BitVec.xor_eq_zero_iff]
  rcases md with zero | full
  · have read := readSegment w zero len
    have tag : V 246 = 1#64 := congrArg Prod.fst (read.header.trans seg.2.2.1)
    constructor
    · simp [e370, e367, e366, e365, tag, two]
    · intro h
      rw [e435, e434, Bool.and_eq_true, Bool.and_eq_true] at h
      have hit := h.2.1
      exact ⟨zero, by simpa [e363, e362, e361, i3, i4, zero, one, BitVec.xor_eq_zero_iff] using hit⟩
  · have none : bit V 240 = false := by rw [e240, i4, full, i6, len]; rfl
    simp [e370, e367, scope, none, e435, e434, e433]

#assert_std_axioms readSegment selectedByte matchScope
#print axioms readSegment
#print axioms selectedByte
#print axioms matchScope
end PanZk.Zkvm.SolanaSquared.DirectoryWebChild
