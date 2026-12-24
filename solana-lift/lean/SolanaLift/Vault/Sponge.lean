-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Keccak.TurboShake50Slab

/-!
# TurboSHAKE256 soaked in piece by piece

`TurboShake50Slab.turbo50` is the digest of a whole message, padded and cut into blocks. A program that hashes a message as it comes keeps the sponge's 25 lanes and how far its last block is. `soaked msg` is
what those lanes are when `msg` went in: `soaked_more` and `soaked_full` say what a few more bytes change, inside a block and at its end, and `ended` that the two bytes of the padding and a last permutation
leave the digest.
-/

namespace SolanaLift.Vault.Sponge
open Dsig.Compiler.SlabKeccak PanZk.Keccak.Keccak256Slab PanZk.Keccak.TurboShake50Slab

set_option autoImplicit false

/-- The lanes when the bytes `msg` were soaked in: the blocks that are full permuted, the rest of it in the lanes. -/
def soaked (msg : List UInt8) : Nat → BitVec 64 := absorbLimbs (state (byteAt msg) (msg.length / 136)) (byteAt msg) (msg.length / 136)

/-- Bytes placed in a block, from its byte `p` on. -/
def patch (p : Nat) (bs : List UInt8) (q : Nat) : UInt8 := if p ≤ q then byteAt bs (q - p) else 0
/-- What bytes of a block add to a lane. -/
def added (P : Nat → UInt8) (j : Nat) : BitVec 64 := if j < 17 then limbOfBytes P j else 0
/-- The padding of a message that ends at byte `p` of its last block. -/
def ends (p q : Nat) : UInt8 := (if q = p then 0x1F else 0) ^^^ (if q = 135 then 0x80 else 0)

theorem byteAt_out : ∀ (l : List UInt8) {p : Nat}, l.length ≤ p → byteAt l p = 0
  | [], _, _ => rfl
  | _ :: _, 0, h => absurd h (by simp)
  | _ :: l, p + 1, h => byteAt_out l (p := p) (by simpa using h)

theorem limb_congr {P R : Nat → UInt8} {j : Nat} (h : ∀ q, 8 * j ≤ q → q < 8 * j + 8 → P q = R q) : limbOfBytes P j = limbOfBytes R j := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [limbOfBytes_bit _ _ _ hi, limbOfBytes_bit _ _ _ hi]
  unfold blockBit
  rw [h _ (by omega) (by omega)]

theorem limb_xor (P R : Nat → UInt8) (j : Nat) : limbOfBytes (fun q => P q ^^^ R q) j = limbOfBytes P j ^^^ limbOfBytes R j := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_xor, limbOfBytes_bit _ _ _ hi, limbOfBytes_bit _ _ _ hi, limbOfBytes_bit _ _ _ hi]
  simp [blockBit, UInt8.toNat_xor, Nat.testBit_xor]

theorem limb_zero {P : Nat → UInt8} {j : Nat} (h : ∀ q, 8 * j ≤ q → q < 8 * j + 8 → P q = 0) : limbOfBytes P j = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [limbOfBytes_bit _ _ _ hi]
  unfold blockBit
  rw [h _ (by omega) (by omega)]; simp

theorem limb_shift (P : Nat → UInt8) (k j : Nat) : limbOfBytes P (17 * k + j) = limbOfBytes (fun q => P (136 * k + q)) j := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [limbOfBytes_bit _ _ _ hi, limbOfBytes_bit _ _ _ hi]
  unfold blockBit
  rw [show (64 * (17 * k + j) + i) / 8 = 136 * k + (64 * j + i) / 8 by omega, show (64 * (17 * k + j) + i) % 8 = (64 * j + i) % 8 by omega]

theorem perm_congr {s t : Nat → BitVec 64} (h : ∀ j, j < 25 → s j = t j) : ∀ j, j < 25 → keccakP12 s j = keccakP12 t j := fun j hj => keccakRounds_congr h 12 j hj

theorem absorb_congr {s t : Nat → BitVec 64} {P R : Nat → UInt8} {k : Nat} (hs : ∀ j, j < 25 → s j = t j) (h : ∀ q, 136 * k ≤ q → q < 136 * k + 136 → P q = R q) :
    ∀ j, j < 25 → absorbLimbs s P k j = absorbLimbs t R k j := fun j hj => by
  unfold absorbLimbs
  split
  · rw [hs j hj, limb_congr fun q h1 h2 => h q (by omega) (by omega)]
  · exact hs j hj

theorem state_congr {P R : Nat → UInt8} : ∀ (k : Nat), (∀ q, q < 136 * k → P q = R q) → ∀ j, j < 25 → state P k j = state R k j
  | 0, _, _, _ => rfl
  | k + 1, h, j, hj => perm_congr (absorb_congr (state_congr k fun q hq => h q (by omega)) fun q _ hq => h q (by omega)) j hj

/-- The bytes that come next, in the block that the message ends in. -/
theorem next_bytes (msg bs : List UInt8) (q : Nat) :
    byteAt (msg ++ bs) (136 * (msg.length / 136) + q) = byteAt msg (136 * (msg.length / 136) + q) ^^^ patch (msg.length % 136) bs q := by
  rw [byteAt_append]
  unfold patch
  by_cases h : 136 * (msg.length / 136) + q < msg.length
  · rw [ite_eq_left h, ite_eq_right (by omega)]; simp
  · rw [ite_eq_right h, ite_eq_left (by omega), byteAt_out msg (by omega), show 136 * (msg.length / 136) + q - msg.length = q - msg.length % 136 by omega]; simp

theorem joined_ (msg bs : List UInt8) : ∀ j, j < 25 → absorbLimbs (state (byteAt (msg ++ bs)) (msg.length / 136)) (byteAt (msg ++ bs)) (msg.length / 136) j =
    soaked msg j ^^^ added (patch (msg.length % 136) bs) j := fun j hj => by
  have same : state (byteAt (msg ++ bs)) (msg.length / 136) j = state (byteAt msg) (msg.length / 136) j :=
    state_congr _ (fun q hq => by rw [byteAt_append, ite_eq_left (by omega)]) j hj
  unfold soaked added absorbLimbs
  split
  · rw [same, limb_shift, limb_congr (R := fun q => byteAt msg (136 * (msg.length / 136) + q) ^^^ patch (msg.length % 136) bs q) fun q _ _ => next_bytes msg bs q, limb_xor, ← limb_shift,
      BitVec.xor_assoc]
  · rw [same]; simp

/-- **More bytes inside a block are added to the lanes.** -/
theorem soaked_more {msg bs : List UInt8} (fits : msg.length % 136 + bs.length < 136) : ∀ j, j < 25 → soaked (msg ++ bs) j = soaked msg j ^^^ added (patch (msg.length % 136) bs) j := fun j hj => by
  rw [← joined_ msg bs j hj]
  unfold soaked
  rw [show (msg ++ bs).length / 136 = msg.length / 136 by rw [List.length_append]; omega]

/-- **And those that end one are, and the lanes permuted.** -/
theorem soaked_full {msg bs : List UInt8} (full : msg.length % 136 + bs.length = 136) :
    ∀ j, j < 25 → soaked (msg ++ bs) j = keccakP12 (fun i => soaked msg i ^^^ added (patch (msg.length % 136) bs) i) j := fun j hj => by
  have k : (msg ++ bs).length / 136 = msg.length / 136 + 1 := by rw [List.length_append]; omega
  have none_ : soaked (msg ++ bs) j = state (byteAt (msg ++ bs)) (msg.length / 136 + 1) j := by
    unfold soaked absorbLimbs
    rw [k]
    split
    · rw [limb_zero fun q h1 _ => byteAt_out _ (by rw [List.length_append]; omega)]; simp
    · rfl
  rw [none_]
  exact perm_congr (joined_ msg bs) j hj

theorem soaked_nil (j : Nat) : soaked [] j = 0 := by
  show absorbLimbs (fun _ => 0#64) (byteAt []) 0 j = 0
  unfold absorbLimbs
  split
  · rw [limb_zero (P := byteAt []) fun _ _ _ => rfl]; exact BitVec.xor_zero
  · rfl

/-- **The padding, and a last permutation, leave the state that the digest is read from.** -/
theorem ended (msg : List UInt8) : ∀ j, j < 25 → state (pad msg) (blocks msg.length) j = keccakP12 (fun i => soaked msg i ^^^ added (ends (msg.length % 136)) i) j := fun j hj => by
  refine perm_congr (fun i hi => ?_) j hj
  have same : state (pad msg) (msg.length / 136) i = state (byteAt msg) (msg.length / 136) i := state_congr _ (fun q hq => by
    unfold pad padAt lastByte
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]; simp) i hi
  unfold soaked added absorbLimbs
  split
  · rw [same, limb_shift, limb_congr (R := fun q => byteAt msg (136 * (msg.length / 136) + q) ^^^ ends (msg.length % 136) q) fun q _ _ => ?_, limb_xor, ← limb_shift, BitVec.xor_assoc]
    unfold pad padAt lastByte ends
    rw [UInt8.xor_assoc]
    congr 2
    · by_cases c : q = msg.length % 136
      · rw [ite_eq_left (by omega), ite_eq_left c]
      · rw [ite_eq_right (by omega), ite_eq_right c]
    · by_cases c : q = 135
      · rw [ite_eq_left (by omega), ite_eq_left c]
      · rw [ite_eq_right (by omega), ite_eq_right c]
  · rw [same]; simp

end SolanaLift.Vault.Sponge
