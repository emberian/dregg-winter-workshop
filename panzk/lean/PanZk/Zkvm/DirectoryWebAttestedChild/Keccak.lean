-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.WitnessedCall.KeccakAgree
import PanZk.WitnessedCall.QuorumEntry

/-! # Keccak-256 on the quorum and pqtlsn representations

Use the established permutation and byte bridges at every absorption.
The quorum's `chunks` drops an incomplete block, while `blocks136`
keeps it. They agree here because padding produces a positive multiple
of 136, including the single-byte padding case.
-/

namespace PanZk.Zkvm.SolanaSquared.DirectoryWebChild
open PanZk.Zkvm.MlDsaBook (stateWords stateWords_congr stateWords_zero stateWords_keccakF
  xorBytes_stateWords wordByte wordByte_zero wordByte_testBit uint8_eq_of_testBit stateByte_stateWords)
open PanZk.WitnessedCall (keccakF_agree lanesOf lanesOf_lt)
open PanZk.WitnessedCall.Quorum (padWith padWith_length hashWith absorbWith keccak256)
open PqTlsn.Spec.Keccak (State keccakPad blocks136 absorb leLane squeeze32 keccak256Sponge)
open Dsig.Emit.MlDsa (chunks shakeSqueeze zeroState xorBytes keccakF)
set_option autoImplicit false

private theorem padded (msg : List UInt8) : padWith 1 136 msg = keccakPad msg := by
  unfold padWith keccakPad
  dsimp only
  have lt := Nat.mod_lt msg.length (by decide : 0 < 136)
  by_cases h : 136 - msg.length % 136 = 1
  · rw [ite_eq_left (by omega), ite_eq_left h] <;> rfl
  · rw [ite_eq_right (by omega), ite_eq_right h, show 136 - 1 - msg.length % 136 - 1 =
        136 - msg.length % 136 - 2 by omega]

private theorem chunked (xs : List UInt8) (k : Nat) (len : xs.length = 136 * (k + 1)) :
    chunks 136 xs = blocks136 xs := by
  induction k generalizing xs with
  | zero =>
    rw [blocks136, ite_eq_left (by omega), chunks, len]
    change [xs.take 136] = [xs]
    rw [List.take_of_length_le (by omega)]
  | succ k ih =>
    have h : (xs.drop 136).length = 136 * (k + 1) := by rw [List.length_drop]; omega
    rw [blocks136, ite_eq_right (by omega), ← ih _ h]
    unfold chunks
    rw [show xs.length / 136 = (k+1)+1 by omega, show (xs.drop 136).length / 136 = k+1 by omega,
      List.range_succ_eq_map, List.map_cons, List.map_map]
    refine congrArg (List.cons (xs.take 136)) ?_
    apply List.map_congr_left
    intro i _
    dsimp only [Function.comp_apply]
    rw [List.drop_drop, show 136 * (i+1) = 136 + 136*i by omega]

private theorem lane_byte (blk : List UInt8) (i : Nat) :
    wordByte (leLane blk (i/8)).toBitVec (i%8) = blk.getD i 0 := by
  apply uint8_eq_of_testBit
  intro b hb
  rw [wordByte_testBit, decide_eq_true hb, Bool.true_and]
  have lt : 8 * (i%8) + b < 64 := by omega
  unfold leLane
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ofBoolListLE, lt,
    decide_true, Bool.true_and, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range lt, Option.map_some, Option.getD_some,
    show 8 * (i/8) + (8 * (i%8) + b) / 8 = i by omega, show (8 * (i%8) + b) % 8 = b by omega]
  rfl

private theorem absorb_one (s : State) (blk : List UInt8) (hl : blk.length ≤ 136) :
    keccakF (xorBytes (stateWords (lanesOf s)) blk) = stateWords (lanesOf (absorb s blk)) := by
  let w := fun j => if j < 17 then (leLane blk j).toBitVec else 0#64
  have bytes : ∀ i, i < 200 →
      (if i < blk.length then blk.getD i 0 else 0) = wordByte (w (i/8)) (i%8) := by
    intro i _
    dsimp only [w]
    by_cases lt : i < blk.length
    · rw [ite_eq_left lt, ite_eq_left (by omega), lane_byte]
    · rw [ite_eq_right lt]
      split
      · rw [lane_byte, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
      · rw [wordByte_zero]
  let x := Vector.ofFn fun j : Fin 25 => if j.val < 17 then s[j] ^^^ leLane blk j.val else s[j]
  have eq : stateWords (fun j => lanesOf s j ^^^ w j) = stateWords (lanesOf x) := by
    apply stateWords_congr
    intro j hj
    rw [lanesOf_lt _ _ hj, lanesOf_lt _ _ hj]
    simp only [x, Vector.getElem_ofFn, Fin.getElem_fin, w]
    split <;> simp
  rw [xorBytes_stateWords _ _ w (by omega) bytes, eq, stateWords_keccakF]
  apply stateWords_congr
  intro j hj
  rw [lanesOf_lt _ _ hj, absorb, keccakF_agree _ _ hj]

private theorem fold_agree (blocks : List (List UInt8)) (s : State)
    (hl : ∀ b ∈ blocks, b.length ≤ 136) :
    blocks.foldl (fun st b => keccakF (xorBytes st b)) (stateWords (lanesOf s)) =
      stateWords (lanesOf (blocks.foldl absorb s)) := by
  induction blocks generalizing s with
  | nil => rfl
  | cons b bs ih =>
    rw [List.foldl_cons, List.foldl_cons, absorb_one _ _ (hl b List.mem_cons_self)]
    exact ih _ (fun t ht => hl t (List.mem_cons_of_mem _ ht))

private theorem squeeze (s : State) :
    (shakeSqueeze 136 (stateWords (lanesOf s)) 1).take 32 = squeeze32 s := by
  simp only [shakeSqueeze, List.append_nil, squeeze32]
  apply List.ext_getElem (by simp)
  intro i _ hi
  have h : i < 32 := by simpa using hi
  simp only [List.getElem_take, List.getElem_map, List.getElem_range]
  rw [stateByte_stateWords _ _ (by omega), wordByte, lanesOf_lt _ _ (by omega),
    getElem!_pos _ (i/8) (by omega), Nat.shiftRight_eq_div_pow] <;> rfl

theorem keccak256_eq_keccak256Sponge (msg : List UInt8) :
    keccak256 msg = keccak256Sponge msg := by
  let xs := padWith 1 136 msg
  have len : xs.length = 136 * (msg.length / 136 + 1) :=
    padWith_length 1 136 msg (by decide)
  have short : ∀ b ∈ chunks 136 xs, b.length ≤ 136 := by
    intro b hb
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
    exact List.length_take_le ..
  have zero : stateWords (lanesOf (Vector.replicate 25 (0 : UInt64))) = zeroState := by
    rw [← stateWords_zero]
    apply stateWords_congr
    intro i hi
    simp [lanesOf_lt _ i hi]
  unfold keccak256 hashWith absorbWith keccak256Sponge
  rw [← zero, fold_agree _ _ short, chunked xs _ len]
  have pad : xs = keccakPad msg := padded msg
  rw [pad]
  exact squeeze _

-- Empty, combined padding byte, exact block, partial second block,
-- and a nonconstant multi-block message.
#guard ([0, 1, 134, 135, 136, 137, 271, 272, 411] : List Nat).all (fun n =>
  let msg := (List.range n).map UInt8.ofNat
  keccak256 msg == keccak256Sponge msg)
#guard (chunks 136 ([1] : List UInt8)) != blocks136 [1]

#assert_std_axioms keccak256_eq_keccak256Sponge
end PanZk.Zkvm.SolanaSquared.DirectoryWebChild
