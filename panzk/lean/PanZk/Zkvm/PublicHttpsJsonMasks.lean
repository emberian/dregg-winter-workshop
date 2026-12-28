-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.PublicHttpsJsonControl

/-! # State tests, whitespace and the two non-consuming transitions -/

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


def skipSpace (s : Word) (b : Nat) : Bool :=
  (((decide (s = 0#64) || decide (s = 1#64)) || (decide (s = 2#64) || decide (s = 5#64))) ||
    (decide (s = 6#64) || decide (s = 7#64))) && white b

def activeAt (s : Word) (b : Nat) (k : Word) : Bool := !skipSpace s b && decide (s = k)

structure Masks (V : Val) (s : Word) (b : Nat) : Prop where
  skip : bit V 293 = skipSpace s b
  active : bit V 295 = !skipSpace s b
  zero : bit V 229 = decide (s = 0#64)
  one : bit V 231 = decide (s = 1#64)
  two : bit V 233 = decide (s = 2#64)
  three : bit V 235 = decide (s = 3#64)
  four : bit V 55 = decide (s = 4#64)
  five : bit V 57 = decide (s = 5#64)
  six : bit V 237 = decide (s = 6#64)
  seven : bit V 239 = decide (s = 7#64)

theorem Wiring.masks (w : Wiring cell m sp x y V) : Masks V (V 3) (V 135).toNat := by
  obtain ⟨_, z,o,t,a,f,g,h,i,_⟩ := w.literals
  have ws : bit V 151 = white (V 135).toNat := w.classify.isWS.2
  have h54 :
      V 54 = V 3 ^^^ V 29 ∧
      bit V 55 = decide (V 54 = 0#64) ∧
      V 56 = V 3 ^^^ V 30 ∧
      bit V 57 = decide (V 56 = 0#64) ∧ True :=
    ((w.source.drop 30).take 4).equations
  obtain ⟨e54, e55, e56, e57, _⟩ := h54
  have h228 :
      V 228 = V 3 ^^^ V 25 ∧
      bit V 229 = decide (V 228 = 0#64) ∧
      V 230 = V 3 ^^^ V 26 ∧
      bit V 231 = decide (V 230 = 0#64) ∧
      V 232 = V 3 ^^^ V 27 ∧
      bit V 233 = decide (V 232 = 0#64) ∧
      V 234 = V 3 ^^^ V 28 ∧
      bit V 235 = decide (V 234 = 0#64) ∧
      V 236 = V 3 ^^^ V 31 ∧
      bit V 237 = decide (V 236 = 0#64) ∧
      V 238 = V 3 ^^^ V 32 ∧
      bit V 239 = decide (V 238 = 0#64) ∧ True :=
    ((w.source.drop 203).take 12).equations
  obtain ⟨e228, e229, e230, e231, e232, e233, e234, e235, e236, e237, e238, e239, _⟩ := h228
  have h288 :
      bit V 288 = (bit V 229 || bit V 231) ∧
      bit V 289 = (bit V 233 || bit V 57) ∧
      bit V 290 = (bit V 288 || bit V 289) ∧
      bit V 291 = (bit V 237 || bit V 239) ∧
      bit V 292 = (bit V 290 || bit V 291) ∧
      bit V 293 = (bit V 292 && bit V 151) ∧
      bit V 294 = !bit V 293 ∧
      bit V 295 = (bit V 35 && bit V 294) ∧ True :=
    ((w.source.drop 259).take 8).equations
  obtain ⟨e288, e289, e290, e291, e292, e293, e294, e295, _⟩ := h288
  constructor <;> simp only [*, BitVec.xor_eq_zero_iff, w.live, Bool.true_and, skipSpace]

def replay (s : Word) (b : Nat) : Bool :=
  (activeAt s b 2#64 && !decide (b = 93)) || (activeAt s b 4#64 && delimiter b)

theorem Wiring.repeatBit (w : Wiring cell m sp x y V) :
    bit V 352 = (activeAt (V 3) (V 135).toNat 2#64 && !decide ((V 135).toNat = 93)) ∧
    bit V 437 = (activeAt (V 3) (V 135).toNat 4#64 && delimiter (V 135).toNat) ∧
    bit V 439 = (activeAt (V 3) (V 135).toNat 4#64 && !delimiter (V 135).toNat) := by
  have rb : bit V 163 = decide ((V 135).toNat = 93) := w.classify.isRBrack.2
  have del : bit V 227 = delimiter (V 135).toNat := w.classify.isDelim.2
  have h349 :
      bit V 349 = (bit V 295 && bit V 233) ∧
      bit V 350 = (bit V 349 && bit V 163) ∧
      bit V 351 = !bit V 163 ∧
      bit V 352 = (bit V 349 && bit V 351) ∧ True :=
    ((w.source.drop 324).take 4).equations
  obtain ⟨e349, e350, e351, e352, _⟩ := h349
  have h436 :
      bit V 436 = (bit V 295 && bit V 55) ∧
      bit V 437 = (bit V 436 && bit V 227) ∧
      bit V 438 = !bit V 227 ∧
      bit V 439 = (bit V 436 && bit V 438) ∧ True :=
    ((w.source.drop 416).take 4).equations
  obtain ⟨e436, e437, e438, e439, _⟩ := h436
  simp only [e352, e349, e351, e436, e437, e438, e439, w.masks.active,
    w.masks.two, w.masks.four, rb, del, activeAt, and_self]

def cur (x : SRec) (i : Nat) := x.carry.getD i 0#64

def currentByte (m : Heap) (x : SRec) := streamByte m (cur x 0) x.arg0.toNat

theorem Wiring.here (w : Wiring cell m sp x y V) : (V 135).toNat = currentByte m x := by
  rw [w.byte, w.pos, w.carry 0 (by decide)]; rfl

theorem Wiring.position (w : Wiring cell m sp x y V) :
    y.arg0 = if replay (cur x 1) (currentByte m x) then x.arg0 else x.arg0 + 1#64 := by
  obtain ⟨el, en, _⟩ := w.repeatBit
  obtain ⟨_, _, one, _⟩ := w.literals
  have h136 :
      V 136 = V 0 + V 26 ∧ True :=
    ((w.source.drop 111).take 1).equations
  obtain ⟨e136, _⟩ := h136
  have h701 :
      bit V 701 = (bit V 352 || bit V 437) ∧
      V 702 = (if bit V 701 then V 0 else V 136) ∧ True :=
    ((w.source.drop 683).take 2).equations
  obtain ⟨e701, e702, _⟩ := h701
  have st : V 3 = cur x 1 := w.carry 1 (by decide)
  rw [w.next, e702, e701, el, en, e136, one, st, w.here, w.pos]
  rfl

theorem Wiring.header (w : Wiring cell m sp x y V) : Json.header y = Json.header x := by
  unfold Json.header
  rw [w.out, w.last, w.lim]
  exact congrArg (fun u => (x.arg1, u)) (Prod.ext (w.carry 0 (by decide))
    (Prod.ext (w.carry 5 (by decide)) (Prod.ext (w.carry 6 (by decide))
      (Prod.ext (w.carry 15 (by decide)) (w.carry 16 (by decide))))))

#assert_std_axioms Wiring.position Wiring.header
#print axioms Wiring.position
end PanZk.Zkvm.SolanaSquared.PublicHttps.Json
