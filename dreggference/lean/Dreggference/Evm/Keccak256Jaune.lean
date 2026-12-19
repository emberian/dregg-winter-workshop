-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.KeccakBridge
import Dsig.Emit.Keccak256
import Dsig.CallTree.CallTree
import Dsig.Spine.OpeningExtractHonest

/-!
# `Dsig.Emit.keccak256` is the EVM's `KECCAK256`

`keccak256_eq_jaune`: for every message, the 32 bytes of `Dsig.Emit.keccak256` (the Keccak-256 the
binary system's Keccak Merkle suite hashes with, `BinPcsVerify.keccakDigest`) are the 32 big-endian
bytes of Jaune's `Bytes.keccak` (the hash Jaune's EVM evaluates the `KECCAK256` opcode with). So a
statement that a program's `KECCAK256` result is `hashNode (.keccak 32) ...` reads off the opcode.

The route is `KeccakBridge.keccak256Words_eq_jaune` (the circuit's Keccak-256 on 25 limbs is
Jaune's): the two Lean sponges agree lane by lane.

* `lane_keccakRound` / `lane_keccakF1600`: a round of `Dsig.Emit.keccakRound` on a
  `KeccakState` is `SlabKeccak.keccakRoundBV` on its lanes (both are `roundB` bit by bit,
  `CallTree.ksBit_keccakRound`, `SlabKeccak.keccakRoundBV_bit`), so `keccakF1600` is
  `Dsig.Compiler.SlabKeccak.keccakF` on the lanes.
* `agree_stAt`: the byte sponge's state before block `k` (`OpeningExtractHonest.stAt`) has the
  lanes of `Keccak256Slab.spongeState (k256Pad msg) k`; `agree_inAt_last`: the last call's input
  (the last bytes, `0x01`, `0x80` at byte 135) has the lanes of the last `absorbLimbs`.
* `keccak256_eq_words`: the squeezed 32 bytes are `keccak256Words msg` as little-endian bytes.
-/

namespace Dreggference.Evm.Keccak256Jaune

open Dsig.Emit Dsig.Emit.Duplex
open Dsig.Compiler.SlabKeccak (keccakRoundBV keccakRoundBV_bit keccakRoundBV_congr stateBits
  limbOfBytes limbOfBytes_bit blockBit byteOf byteOf_bit le8)
open PanZk.Keccak.Keccak256Slab (spongeState absorbLimbs k256Pad k256Blocks k256Last keccak256Words)
open Dsig.Compiler.SlabKeccak (keccakF keccakFRounds keccakFRounds_succ keccakFRounds_congr rcF)
open Dsig.Emit.MlDsa (keccakRC kn)

set_option autoImplicit false

/-- The 25 lanes of a state as bit vectors. -/
def lanes (st : KeccakState) (j : Nat) : BitVec 64 := (getLaneKs st j).toBitVec

/-- A state has the lanes `f` (below 25). -/
def Agree (st : KeccakState) (f : Nat → BitVec 64) : Prop := ∀ j, j < 25 → lanes st j = f j

/-! ## The permutation -/

theorem stateBits_lanes (st : KeccakState) : stateBits (lanes st) = Dsig.CallTree.ksBit st := rfl

theorem lane_keccakRound (st : KeccakState) (rc : UInt64) (j : Nat) (hj : j < 25) :
    lanes (keccakRound st rc) j = keccakRoundBV rc.toBitVec (lanes st) j := by
  apply BitVec.eq_of_getLsbD_eq
  intro z hz
  rw [keccakRoundBV_bit rc _ j z hz, stateBits_lanes]
  have h := Dsig.CallTree.ksBit_keccakRound st rc (kn j z) (by unfold kn; omega)
  unfold Dsig.CallTree.ksBit at h
  unfold kn at h ⊢
  rw [show (64 * j + z) / 64 = j by omega, show (64 * j + z) % 64 = z by omega] at h
  exact h

/-- `keccakF1600` is the 24 rounds of `keccakRC` in order. -/
theorem keccakF1600_eq_foldl (st : KeccakState) :
    keccakF1600 st = keccakRC.toList.foldl keccakRound st := rfl

theorem agree_rounds (st : KeccakState) (f : Nat → BitVec 64) (h : Agree st f) :
    ∀ n, n ≤ 24 → Agree ((keccakRC.toList.take n).foldl keccakRound st) (keccakFRounds n f)
  | 0, _ => h
  | n + 1, hn => by
    intro j hj
    have hlen : n < keccakRC.toList.length := by
      show n < 24; omega
    rw [List.take_add_one, List.getElem?_eq_getElem hlen, Option.toList_some, List.foldl_append,
      List.foldl_cons, List.foldl_nil, lane_keccakRound _ _ j hj, keccakFRounds_succ]
    have hrc : (keccakRC.toList[n]'hlen).toBitVec = rcF n := by
      unfold rcF
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_toList.symm, List.getElem?_eq_getElem hlen]
      rfl
    rw [hrc]
    exact keccakRoundBV_congr _ (fun i hi => agree_rounds st f h n (by omega) i hi) j

theorem agree_keccakF1600 (st : KeccakState) (f : Nat → BitVec 64) (h : Agree st f) :
    Agree (keccakF1600 st) (keccakF f) := by
  have := agree_rounds st f h 24 (Nat.le_refl _)
  rw [show keccakRC.toList.take 24 = keccakRC.toList from rfl] at this
  rw [keccakF1600_eq_foldl]
  exact this

/-! ## Bytes and lanes -/

open Dsig.Spine.OpeningExtractHonest (byteAt)

/-- Bit `u` of rate byte `b` is bit `8 (b mod 8) + u` of lane `b / 8`. -/
theorem byteAt_bit (st : KeccakState) (b u : Nat) (hu : u < 8) :
    (byteAt st b).toNat.testBit u = (lanes st (b / 8)).getLsbD (8 * (b % 8) + u) := by
  unfold byteAt lanes
  generalize getLaneKs st (b / 8) = lane
  have hSh : (((b % 8) * 8).toUInt64).toNat = (b % 8) * 8 := by
    have : (b % 8) * 8 < 2 ^ 64 := by omega
    simp [Nat.mod_eq_of_lt this]
  rw [show (lane >>> ((b % 8) * 8).toUInt64).toUInt8.toNat =
      (lane >>> ((b % 8) * 8).toUInt64).toNat % (2 ^ 8) by rfl]
  rw [Nat.testBit_mod_two_pow, show decide (u < 8) = true by simp [hu], Bool.true_and]
  show (lane >>> ((b % 8) * 8).toUInt64).toBitVec.getLsbD u = lane.toBitVec.getLsbD (8 * (b % 8) + u)
  have hUshr : (lane >>> ((b % 8) * 8).toUInt64).toBitVec = lane.toBitVec >>> ((b % 8) * 8) := by
    rw [UInt64.toBitVec_shiftRight, BitVec.ushiftRight_eq', BitVec.toNat_umod,
      show (64 : BitVec 64).toNat = 64 by decide]
    have hlt : ((b % 8) * 8).toUInt64.toBitVec.toNat = (b % 8) * 8 := hSh
    rw [hlt, Nat.mod_eq_of_lt (by omega)]
  rw [hUshr, BitVec.getLsbD_ushiftRight, Nat.mul_comm]

/-- Bit `z` of rate lane `j` is bit `z mod 8` of rate byte `8 j + z / 8`. -/
theorem lane_bit (st : KeccakState) (j z : Nat) (hz : z < 64) :
    (lanes st j).getLsbD z = (byteAt st (8 * j + z / 8)).toNat.testBit (z % 8) := by
  rw [byteAt_bit _ _ _ (Nat.mod_lt _ (by decide)), show (8 * j + z / 8) / 8 = j by omega,
    show 8 * ((8 * j + z / 8) % 8) + z % 8 = z by omega]

open Dsig.Spine.OpeningExtract (capacity) in
theorem lane_of_capacity {X st : KeccakState} (h : capacity X = capacity st) (j : Nat)
    (hj1 : 17 ≤ j) (hj2 : j < 25) : lanes X j = lanes st j := by
  have e := congrArg (fun l : List UInt64 => l.getD (j - 17) 0) h
  simp only [capacity] at e
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_map, List.getElem?_range (by omega)] at e
  simp only [Option.map_some, Option.getD_some] at e
  unfold lanes
  rw [show j = 17 + (j - 17) by omega, e]

/-- A state whose rate bytes are another's xored with `blk` and whose capacity is the other's has
the lanes `absorbLimbs` gives when block `k` of `P` is `blk`. -/
theorem agree_absorb {X st : KeccakState} {f : Nat → BitVec 64} (h : Agree st f)
    (P : Nat → UInt8) (k : Nat) (blk : Nat → UInt8)
    (hbytes : ∀ b, b < 136 → byteAt X b = byteAt st b ^^^ blk b)
    (hcap : Dsig.Spine.OpeningExtract.capacity X = Dsig.Spine.OpeningExtract.capacity st)
    (hblk : ∀ b, b < 136 → blk b = P (136 * k + b)) :
    Agree X (absorbLimbs f P k) := by
  intro j hj
  unfold absorbLimbs
  by_cases h17 : j < 17
  · rw [ite_eq_left h17]
    apply BitVec.eq_of_getLsbD_eq
    intro z hz
    rw [lane_bit _ _ _ hz, hbytes _ (by omega), BitVec.getLsbD_xor, limbOfBytes_bit _ _ _ hz,
      UInt8.toNat_xor, Nat.testBit_xor, ← h j hj, lane_bit _ _ _ hz, hblk _ (by omega)]
    unfold blockBit
    rw [show (64 * (17 * k + j) + z) / 8 = 136 * k + (8 * j + z / 8) by omega,
      show (64 * (17 * k + j) + z) % 8 = z % 8 by omega]
  · rw [ite_eq_right h17, lane_of_capacity hcap j (by omega) hj]
    exact h j hj

/-! ## The sponge -/

open Dsig.Spine.OpeningExtractHonest (stAt inAt finalIn xorList byteAt_xorList capacity_xorList
  byteAt_finalIn capacity_finalIn getD_pad spongeWith_eq output_eq length_drop_last) in
section
variable (msg : List UInt8)

/-- The padded message byte at `p`. -/
theorem k256Pad_at (p : Nat) :
    k256Pad msg p = msg.getD p 0 ^^^ (if p = msg.length then 0x01 else 0) ^^^
      (if p = k256Last msg.length then 0x80 else 0) := by
  unfold k256Pad PanZk.Keccak.Keccak256Slab.padAt
  rw [KeccakBridge.byteAt_eq_getD]

theorem agree_stAt : ∀ k, k ≤ msg.length / 136 →
    Agree (stAt keccakF1600 msg k) (spongeState (k256Pad msg) k)
  | 0, _ => by
    intro j _
    show lanes {} j = 0#64
    unfold lanes
    rw [Dsig.Spine.OpeningExtractHonest.getLane_empty]
    rfl
  | k + 1, hk => by
    show Agree (keccakF1600 (xorList (stAt keccakF1600 msg k) 0 ((msg.drop (136 * k)).take 136)))
      (keccakF (absorbLimbs (spongeState (k256Pad msg) k) (k256Pad msg) k))
    apply agree_keccakF1600
    have hlen : ((msg.drop (136 * k)).take 136).length = 136 := by
      have := Nat.div_mul_le_self msg.length 136
      simp only [List.length_take, List.length_drop]; omega
    refine agree_absorb (agree_stAt k (by omega)) (k256Pad msg) k
      (fun b => ((msg.drop (136 * k)).take 136).getD b 0) (fun b hb => ?_)
      (capacity_xorList _ _ _ (by omega)) (fun b hb => ?_)
    · rw [byteAt_xorList _ _ _ _ (by omega) hb]
      unfold Dsig.Spine.OpeningExtractHonest.padAt
      simp
    · rw [k256Pad_at]
      have := Nat.div_mul_le_self msg.length 136
      unfold k256Last
      rw [ite_eq_right (by omega), ite_eq_right (by omega), UInt8.xor_zero, UInt8.xor_zero,
        List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left hb, List.getElem?_drop,
        ← List.getD_eq_getElem?_getD]

theorem agree_inAt_last :
    Agree (inAt keccakF1600 msg 0x01 (msg.length / 136))
      (absorbLimbs (spongeState (k256Pad msg) (msg.length / 136)) (k256Pad msg) (msg.length / 136)) := by
  unfold inAt
  rw [ite_eq_right (Nat.lt_irrefl _)]
  have hr := length_drop_last msg
  have hlt : (msg.drop (136 * (msg.length / 136))).length < 136 := by
    rw [hr]; exact Nat.mod_lt _ (by decide)
  refine agree_absorb (agree_stAt msg _ (Nat.le_refl _)) (k256Pad msg) (msg.length / 136)
    (fun b => (msg.drop (136 * (msg.length / 136)) ++
      Dsig.Spine.OpeningExtractHonest.padBytes 0x01 (msg.drop (136 * (msg.length / 136))).length).getD b 0)
    (fun b hb => byteAt_finalIn _ _ _ hlt b hb) (capacity_finalIn _ _ _ hlt) (fun b hb => ?_)
  rw [getD_pad _ _ _ hlt hb, k256Pad_at, hr]
  have hd := Nat.div_add_mod msg.length 136
  have hm := Nat.mod_lt msg.length (show 136 > 0 by decide)
  unfold k256Last
  congr 1
  · congr 1
    · by_cases h1 : b < msg.length % 136
      · rw [ite_eq_left h1, List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD]
      · rw [ite_eq_right h1, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
        rfl
    · by_cases h2 : b = msg.length % 136
      · rw [ite_eq_left h2, ite_eq_left (by omega)]
      · rw [ite_eq_right h2, ite_eq_right (by omega)]
  · by_cases h3 : b = 135
    · rw [ite_eq_left h3, ite_eq_left (by omega)]
    · rw [ite_eq_right h3, ite_eq_right (by omega)]

/-- **The byte sponge's Keccak-256 is the circuit's**, as little-endian bytes of its four words. -/
theorem keccak256_eq_words : keccak256 msg = (keccak256Words msg).flatMap le8 := by
  unfold keccak256
  rw [spongeWith_eq _ _ _ _ (by decide), output_eq, ← List.map_take, List.take_range,
    Nat.min_eq_left (by decide)]
  unfold keccak256Words
  rw [KeccakBridge.flatMap_le8_four]
  have hA := agree_keccakF1600 _ _ (agree_inAt_last msg)
  show _ = (List.range 32).map fun i => byteOf (spongeState (k256Pad msg) (k256Blocks msg.length) (i / 8)) (i % 8)
  apply List.map_congr_left
  intro i hi
  have hi := List.mem_range.1 hi
  apply KeccakBridge.u8_ext
  intro u hu
  rw [byteAt_bit _ _ _ hu, hA _ (by omega), byteOf_bit _ _ _ hu]
  rfl

end

/-- **`Dsig.Emit.keccak256` is Jaune's `KECCAK256`, for every message.** -/
theorem keccak256_eq_jaune (msg : List UInt8) :
    keccak256 msg = (Jaune.Bytes.keccak msg).toBytes := by
  rw [keccak256_eq_words, KeccakBridge.keccak256Words_eq_jaune]

#assert_std_axioms keccak256_eq_jaune

end Dreggference.Evm.Keccak256Jaune
