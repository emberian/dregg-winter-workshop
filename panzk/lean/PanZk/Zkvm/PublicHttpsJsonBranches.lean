-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.PublicHttpsJsonMasks

/-! # Exact parser branch predicates on the byte of a logged scanner edge -/

namespace PanZk.Zkvm.SolanaSquared.PublicHttps.Json

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book (Word)
open PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook
open PanZk.WitnessedCall.Text (streamByte streamBytes)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

variable {cell : Nat} {m : Heap} {sp : SpongeRel} {V : Val} {x y : SRec}


def atState (m : Heap) (x : SRec) (k : Word) := activeAt (cur x 1) (currentByte m x) k

def atByte (m : Heap) (x : SRec) (b : Nat) := decide (currentByte m x = b)

def selected (x : SRec) :=
  (decide (cur x 3 = cur x 6) && decide (cur x 4 = cur x 6)) && decide (cur x 10 = 0#64)

structure Branches (m : Heap) (x : SRec) (V : Val) : Prop where
  space : bit V 293 = skipSpace (cur x 1) (currentByte m x)
  value : bit V 296 = atState m x 0
  start : bit V 305 = (atState m x 0 && selected x)
  obj : bit V 307 = (atState m x 0 && atByte m x 123)
  arr : bit V 308 = (atState m x 0 && atByte m x 91)
  str : bit V 309 = (atState m x 0 && atByte m x 34)
  scalar : bit V 310 = (atState m x 0 && starts (currentByte m x))
  first : bit V 329 = atState m x 1
  later : bit V 330 = atState m x 7
  emptyObj : bit V 332 = (atState m x 1 && atByte m x 125)
  key : bit V 333 = ((atState m x 1 || atState m x 7) && atByte m x 34)
  emptyArr : bit V 350 = (atState m x 2 && atByte m x 93)
  elem : bit V 352 = (atState m x 2 && !atByte m x 93)
  string : bit V 371 = atState m x 3
  close : bit V 408 = ((atState m x 3 && !bit V 374) && atByte m x 34)
  finishScalar : bit V 437 = (atState m x 4 && delimiter (currentByte m x))
  continueScalar : bit V 439 = (atState m x 4 && !delimiter (currentByte m x))
  afterValue : bit V 578 = atState m x 5
  comma : bit V 582 = (atState m x 5 && atByte m x 44)
  endObj : bit V 583 = (atState m x 5 && atByte m x 125)
  endArr : bit V 584 = (atState m x 5 && atByte m x 93)
  colon : bit V 608 = atState m x 6

theorem Wiring.branches (w : Wiring cell m sp x y V) : Branches m x V := by
  obtain ⟨_, z, _⟩ := w.literals
  obtain ⟨space, active, zero, one, two, three, four, five, six, seven⟩ := w.masks
  obtain ⟨el, done, more⟩ := w.repeatBit
  have i1 : V 3 = cur x 1 := w.carry 1 (by decide)
  have i3 : V 5 = cur x 3 := w.carry 3 (by decide)
  have i4 : V 6 = cur x 4 := w.carry 4 (by decide)
  have i6 : V 8 = cur x 6 := w.carry 6 (by decide)
  have i10 : V 12 = cur x 10 := w.carry 10 (by decide)
  have b154 : bit V 154 = decide ((V 135).toNat = 123) := w.classify.isLBrace.2
  have b157 : bit V 157 = decide ((V 135).toNat = 125) := w.classify.isRBrace.2
  have b160 : bit V 160 = decide ((V 135).toNat = 91) := w.classify.isLBrack.2
  have b163 : bit V 163 = decide ((V 135).toNat = 93) := w.classify.isRBrack.2
  have b166 : bit V 166 = decide ((V 135).toNat = 34) := w.classify.isQuote.2
  have b175 : bit V 175 = decide ((V 135).toNat = 44) := w.classify.isComma.2
  have b215 : bit V 215 = starts (V 135).toNat := w.classify.isScalarStart.2
  have h296 :
      bit V 296 = (bit V 295 && bit V 229) ∧
      V 297 = V 5 ^^^ V 8 ∧
      bit V 298 = decide (V 297 = 0#64) ∧
      V 299 = V 6 ^^^ V 8 ∧
      bit V 300 = decide (V 299 = 0#64) ∧
      bit V 301 = (bit V 298 && bit V 300) ∧
      V 302 = V 12 ^^^ V 25 ∧
      bit V 303 = decide (V 302 = 0#64) ∧
      bit V 304 = (bit V 301 && bit V 303) ∧
      bit V 305 = (bit V 296 && bit V 304) ∧
      bit V 306 = (bit V 305 || bit V 60) ∧
      bit V 307 = (bit V 296 && bit V 154) ∧
      bit V 308 = (bit V 296 && bit V 160) ∧
      bit V 309 = (bit V 296 && bit V 166) ∧
      bit V 310 = (bit V 296 && bit V 215) ∧ True :=
    ((w.source.drop 267).take 15).equations
  obtain ⟨e296, e297, e298, e299, e300, e301, e302, e303, e304, e305, e306, e307, e308, e309, e310, _⟩ := h296
  have h329 :
      bit V 329 = (bit V 295 && bit V 231) ∧
      bit V 330 = (bit V 295 && bit V 239) ∧
      bit V 331 = (bit V 329 || bit V 330) ∧
      bit V 332 = (bit V 329 && bit V 157) ∧
      bit V 333 = (bit V 331 && bit V 166) ∧ True :=
    ((w.source.drop 301).take 5).equations
  obtain ⟨e329, e330, e331, e332, e333, _⟩ := h329
  have h349 :
      bit V 349 = (bit V 295 && bit V 233) ∧
      bit V 350 = (bit V 349 && bit V 163) ∧ True :=
    ((w.source.drop 324).take 2).equations
  obtain ⟨e349, e350, _⟩ := h349
  have h371 :
      bit V 371 = (bit V 295 && bit V 235) ∧ True :=
    ((w.source.drop 348).take 1).equations
  obtain ⟨e371, _⟩ := h371
  have h375 :
      bit V 375 = !bit V 374 ∧ True :=
    ((w.source.drop 352).take 1).equations
  obtain ⟨e375, _⟩ := h375
  have h407 :
      bit V 407 = (bit V 371 && bit V 375) ∧
      bit V 408 = (bit V 407 && bit V 166) ∧ True :=
    ((w.source.drop 387).take 2).equations
  obtain ⟨e407, e408, _⟩ := h407
  have h578 :
      bit V 578 = (bit V 295 && bit V 57) ∧
      bit V 579 = (bit V 24 && bit V 578) ∧
      bit V 580 = !bit V 277 ∧
      bit V 581 = (bit V 579 && bit V 580) ∧
      bit V 581 = false ∧
      bit V 582 = (bit V 578 && bit V 175) ∧
      bit V 583 = (bit V 578 && bit V 157) ∧
      bit V 584 = (bit V 578 && bit V 163) ∧ True :=
    ((w.source.drop 560).take 8).equations
  obtain ⟨e578, e579, e580, e581, t582, e582, e583, e584, _⟩ := h578
  have h608 :
      bit V 608 = (bit V 295 && bit V 237) ∧ True :=
    ((w.source.drop 594).take 1).equations
  obtain ⟨e608, _⟩ := h608
  have b := w.here
  constructor <;> simp only [*, BitVec.xor_eq_zero_iff, selected, atState, atByte, activeAt] <;> rfl

/-- String mode bits are carried separately from parser state. -/
structure StringBits (x : SRec) (V : Val) : Prop where
  isKey : bit V 372 = (cur x 9).getLsbD 0
  escaped : bit V 374 = (cur x 9 >>> 1).getLsbD 0
  endKey : bit V 409 = (bit V 408 && bit V 372)
  endValue : bit V 411 = (bit V 408 && !bit V 372)
  escape : bit V 413 = ((bit V 371 && !bit V 374) && bit V 169)
  char : bit V 415 = (bit V 371 && !bit V 408)
  keyChar : bit V 416 = (bit V 415 && bit V 372)

theorem Wiring.stringBits (w : Wiring cell m sp x y V) : StringBits x V := by
  have i9 : V 11 = cur x 9 := w.carry 9 (by decide)
  have h372 :
      bit V 372 = bit V 11 ∧
      V 373 = V 11 >>> 1 ∧
      bit V 374 = bit V 373 ∧
      bit V 375 = !bit V 374 ∧ True :=
    ((w.source.drop 349).take 4).equations
  obtain ⟨e372, e373, e374, e375, _⟩ := h372
  have h409 :
      bit V 409 = (bit V 408 && bit V 372) ∧
      bit V 410 = !bit V 372 ∧
      bit V 411 = (bit V 408 && bit V 410) ∧
      bit V 412 = (bit V 371 && bit V 375) ∧
      bit V 413 = (bit V 412 && bit V 169) ∧
      bit V 414 = !bit V 408 ∧
      bit V 415 = (bit V 371 && bit V 414) ∧
      bit V 416 = (bit V 415 && bit V 372) ∧ True :=
    ((w.source.drop 389).take 8).equations
  obtain ⟨e409, e410, e411, e412, e413, e414, e415, e416, _⟩ := h409
  exact ⟨by rw [e372]; unfold bit; rw [i9], by rw [e374]; unfold bit; rw [e373, i9],
    e409, by rw [e411, e410], by rw [e413, e412, e375], by rw [e415, e414], e416⟩

#assert_std_axioms Wiring.branches Wiring.stringBits
#print axioms Wiring.branches
#print axioms Wiring.stringBits
end PanZk.Zkvm.SolanaSquared.PublicHttps.Json
