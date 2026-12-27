import PanZk.WitnessedCall.TextRegions
import PanZk.WitnessedCall.Primitives
import PanZk.Zkvm.SemVmTranscript
import PanZk.Zkvm.SemVmLinks
import Dsig.Tactics.StdAxioms

/-! # `PanZk.WitnessedCall.ValueCommitGadgets` — the value commitment's hash on words

The parts of the value commitment's proof that do not name its regions (`ValueCommit`):
`Keccak-p[1600, 12]` on 25 words is `Dsig.Emit.keccakP12` (`perm_lane`), `TurboSHAKE256` in block
form (`turboShake_eq`, `absorbFin`), a block's rate words bit by bit (`blockWord_bits`), stream
bits, the word gadgets the regions are written with, the masks and padding of a lane
(`maskLane_eq`), and the message of a block lane. -/

namespace PanZk.WitnessedCall.Text

open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.WitnessedCall
open Dsig.Emit (KeccakState getLaneKs keccakP12 xorByteKs xorLaneKs absorbByteList squeezeByteList keccakRate)
open Dsig.Compiler.SlabKeccak (keccakRoundBV rhoPiLimb thetaLimb colParity rhoOff)
open PanZk.Zkvm.SemVmTranscript (xorBytesFrom placed)

set_option autoImplicit false

/-! ## 1. `Keccak-p[1600, 12]` on words is `Dsig.Emit.keccakP12` -/

/-- The 25 lanes of a sponge state as words. -/
def lanesOf (s : KeccakState) : Nat → BitVec 64 := fun j => (getLaneKs s j).toBitVec

/-- The sponge state whose lanes are the words `st` (missing ones zero). -/
def ksOf (st : List (BitVec 64)) : KeccakState :=
  { a00 := ⟨st.getD 0 0⟩, a01 := ⟨st.getD 1 0⟩, a02 := ⟨st.getD 2 0⟩, a03 := ⟨st.getD 3 0⟩,
    a04 := ⟨st.getD 4 0⟩, a05 := ⟨st.getD 5 0⟩, a06 := ⟨st.getD 6 0⟩, a07 := ⟨st.getD 7 0⟩,
    a08 := ⟨st.getD 8 0⟩, a09 := ⟨st.getD 9 0⟩, a10 := ⟨st.getD 10 0⟩, a11 := ⟨st.getD 11 0⟩,
    a12 := ⟨st.getD 12 0⟩, a13 := ⟨st.getD 13 0⟩, a14 := ⟨st.getD 14 0⟩, a15 := ⟨st.getD 15 0⟩,
    a16 := ⟨st.getD 16 0⟩, a17 := ⟨st.getD 17 0⟩, a18 := ⟨st.getD 18 0⟩, a19 := ⟨st.getD 19 0⟩,
    a20 := ⟨st.getD 20 0⟩, a21 := ⟨st.getD 21 0⟩, a22 := ⟨st.getD 22 0⟩, a23 := ⟨st.getD 23 0⟩,
    a24 := ⟨st.getD 24 0⟩ }

theorem lanesOf_ksOf (st : List (BitVec 64)) (j : Nat) (hj : j < 25) : lanesOf (ksOf st) j = st.getD j 0 := by
  match j, hj with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _
  | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ => rfl
  | _ + 25, h => omega

/-- States with the same lanes are equal. -/
theorem ks_eq_of_lanes (s t : KeccakState) (h : ∀ j < 25, lanesOf s j = lanesOf t j) : s = t :=
  PanZk.Zkvm.SemVmTranscript.ks_ext s t fun j hj => UInt64.eq_of_toBitVec_eq (h j hj)

theorem ksOf_zero : ksOf (List.replicate 25 0#64) = {} := rfl

theorem rotl_toBitVec (x r : UInt64) (hr : r.toNat < 64) :
    (Dsig.Emit.rotl64 x r).toBitVec = x.toBitVec.rotateLeft r.toNat := by
  have he : Dsig.Emit.rotl64 x r = Dsig.Emit.MlDsa.rotl64 x r := by
    unfold Dsig.Emit.rotl64 Dsig.Emit.MlDsa.rotl64
    by_cases h : r = 0 <;> simp [h]
  rw [he]
  apply BitVec.eq_of_getLsbD_eq
  intro z hz
  have := Dsig.Emit.MlDsa.bt_rotl64 x r hr z hz
  unfold Dsig.Emit.MlDsa.bt at this
  rw [this, Dsig.Compiler.SlabKeccak.rotl_bit _ _ _ hz, Nat.mod_eq_of_lt hr]

@[simp] theorem rotateLeft_zero64 (x : BitVec 64) : x.rotateLeft 0 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro z hz
  rw [Dsig.Compiler.SlabKeccak.rotl_bit _ _ _ hz]
  congr 1; omega

/-- One round on words is `Dsig.Emit.keccakRound`, lane by lane. -/
theorem round_lane (s : KeccakState) (rc : UInt64) (i : Nat) (hi : i < 25) :
    keccakRoundBV rc.toBitVec (lanesOf s) i = lanesOf (Dsig.Emit.keccakRound s rc) i := by
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _
  | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ =>
    simp [keccakRoundBV, rhoPiLimb, thetaLimb, colParity, rhoOff, Dsig.Emit.MlDsa.piSrc,
      Dsig.Emit.MlDsa.keccakRho, lanesOf, getLaneKs, Dsig.Emit.keccakRound, rotl_toBitVec]
  | _ + 25, h => omega

/-- `Dsig.Emit.keccakP12` as its rounds. -/
def emitRounds : List UInt64 → KeccakState → KeccakState
  | [], s => s
  | rc :: rcs, s => emitRounds rcs (Dsig.Emit.keccakRound s rc)

/-- The round constants of `Keccak-p[1600, 12]`. -/
def rc12 : List UInt64 :=
  [0x000000008000808B, 0x800000000000008B, 0x8000000000008089, 0x8000000000008003,
   0x8000000000008002, 0x8000000000000080, 0x000000000000800A, 0x800000008000000A,
   0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]

theorem keccakP12_eq (s : KeccakState) : keccakP12 s = emitRounds rc12 s := rfl

theorem rounds_eq (S : Nat → BitVec 64) :
    keccakPRounds 12 12 S = rc12.foldl (fun st rc => keccakRoundBV rc.toBitVec st) S := by
  unfold keccakPRounds
  simp only [List.range_succ, List.range_zero, List.nil_append, List.foldl_append, List.foldl_cons,
    List.foldl_nil, rc12]
  rfl

theorem rounds_lane : ∀ (rcs : List UInt64) (S : Nat → BitVec 64) (s : KeccakState),
    (∀ j < 25, S j = lanesOf s j) →
    ∀ i < 25, rcs.foldl (fun st rc => keccakRoundBV rc.toBitVec st) S i = lanesOf (emitRounds rcs s) i
  | [], _, _, h => h
  | rc :: rcs, S, s, h => by
    refine rounds_lane rcs _ _ (fun j hj => ?_)
    show keccakRoundBV rc.toBitVec S j = _
    rw [Dsig.Compiler.SlabKeccak.keccakRoundBV_congr _ h]
    exact round_lane s rc j hj

/-- **`Keccak-p[1600, 12]` on words is `Dsig.Emit.keccakP12`.** -/
theorem perm_lane (S : Nat → BitVec 64) (s : KeccakState) (h : ∀ j < 25, S j = lanesOf s j) :
    ∀ i < 25, keccakPRounds 12 12 S i = lanesOf (keccakP12 s) i := by
  rw [rounds_eq, keccakP12_eq]
  exact rounds_lane rc12 S s h

/-! ## 2. `TurboSHAKE256` in blocks -/

/-- The sponge after the message `R`, from a block boundary of state `st`, with `k = |R| / 136`
full blocks: each full block xored into the rate and permuted, then the last bytes with the domain
byte `d` after them and `0x80` at byte 135, permuted. -/
def absorbFin (d : UInt8) : Nat → KeccakState → List UInt8 → KeccakState
  | 0, st, R => keccakP12 (xorByteKs (xorByteKs (xorBytesFrom R st 0) R.length d) 135 0x80)
  | k + 1, st, R => absorbFin d k (keccakP12 (xorBytesFrom (R.take 136) st 0)) (R.drop 136)

theorem absorb_block : ∀ (xs ys : List UInt8) (st : KeccakState) (p : Nat),
    p + xs.length = 136 → xs ≠ [] →
    absorbByteList (xs ++ ys) st p = absorbByteList ys (keccakP12 (xorBytesFrom xs st p)) 0
  | [], _, _, _, _, h => absurd rfl h
  | [b], ys, st, p, hp, _ => by
    simp only [List.length_singleton] at hp
    have h1 : (p + 1 == keccakRate) = true := beq_iff_eq.mpr (by show p + 1 = 136; omega)
    simp [absorbByteList, h1, xorBytesFrom]
  | b :: c :: xs, ys, st, p, hp, _ => by
    simp only [List.length_cons] at hp
    have h1 : (p + 1 == keccakRate) = false := beq_eq_false_iff_ne.mpr (by show p + 1 ≠ 136; omega)
    have := absorb_block (c :: xs) ys (xorByteKs st p b) (p + 1) (by simp; omega) (by simp)
    have e : absorbByteList (b :: c :: (xs ++ ys)) st p =
        absorbByteList (c :: (xs ++ ys)) (xorByteKs st p b) (p + 1) := by
      simp only [absorbByteList, h1, Bool.false_eq_true, ↓reduceIte]
    rw [List.cons_append, List.cons_append, e, ← List.cons_append, this]
    rfl

theorem absorb_eq (d : UInt8) : ∀ (k : Nat) (R : List UInt8) (st : KeccakState), R.length / 136 = k →
    keccakP12 (xorByteKs (xorByteKs (absorbByteList R st 0).1 (absorbByteList R st 0).2 d)
      (keccakRate - 1) 0x80) = absorbFin d k st R
  | 0, R, st, hk => by
    rw [PanZk.Zkvm.SemVmTranscript.absorb_noperm R st 0 (by show 0 + R.length < 136; omega)]
    simp [absorbFin, keccakRate]
  | k + 1, R, st, hk => by
    have hR : R = R.take 136 ++ R.drop 136 := (List.take_append_drop 136 R).symm
    have hlen : (R.take 136).length = 136 := by simp; omega
    rw [hR, absorb_block _ _ st 0 (by simpa using hlen) (by intro h; rw [h] at hlen; simp at hlen)]
    rw [absorb_eq d k (R.drop 136) _ (by simp; omega)]
    rw [← hR]
    rfl

/-- **`TurboSHAKE256` in blocks.** -/
theorem turboShake_eq (R : List UInt8) (d : UInt8) (n : Nat) :
    Dsig.Emit.turboShake256List R d n = squeezeByteList n 0 (absorbFin d (R.length / 136) {} R) := by
  unfold Dsig.Emit.turboShake256List
  rw [← absorb_eq d _ R {} rfl]

theorem squeeze_eq (st : KeccakState) : ∀ (m pos : Nat), pos + m ≤ 136 →
    squeezeByteList m pos st =
      (List.range m).map fun t => ((getLaneKs st ((pos + t) / 8)) >>> (((pos + t) % 8) * 8).toUInt64).toUInt8
  | 0, _, _ => rfl
  | m + 1, pos, hle => by
    have hne : (pos + 1 == keccakRate && decide (m > 0)) = false := by
      by_cases hm : m = 0
      · simp [hm]
      · have : (pos + 1 == keccakRate) = false := beq_eq_false_iff_ne.mpr (by show pos + 1 ≠ 136; omega)
        simp [this]
    simp only [squeezeByteList, hne, Bool.false_eq_true, ↓reduceIte]
    rw [squeeze_eq st m (pos + 1) (by omega), List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, Nat.add_zero]
    congr 1
    apply List.map_congr_left
    intro t _
    simp only [Function.comp_apply, show pos + 1 + t = pos + (t + 1) by omega]

theorem leNat_digits (x : Nat) : ∀ (n s : Nat),
    leNat ((List.range' s n).map fun i => x / 256 ^ i % 256) = x / 256 ^ s % 256 ^ n
  | 0, s => by simp [leNat, Nat.mod_one]
  | n + 1, s => by
    rw [List.range'_succ, List.map_cons]
    show x / 256 ^ s % 256 + 256 * leNat ((List.range' (s + 1) n).map fun i => x / 256 ^ i % 256) = _
    rw [leNat_digits x n (s + 1), Nat.pow_succ, ← Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm (256 ^ n) 256,
      Nat.mod_mul]

theorem leWords4_squeeze (st : KeccakState) :
    leWords4 (ofU8 (squeezeByteList 32 0 st)) = (List.range 4).map (lanesOf st) := by
  rw [squeeze_eq st 32 0 (by decide)]
  unfold leWords4
  apply List.map_congr_left
  intro k hk
  show BitVec.ofNat 64 (leNat (slice _ (8 * k) 8)) = _
  have hk4 := List.mem_range.mp hk
  have hs : slice (ofU8 ((List.range 32).map fun t =>
      ((getLaneKs st ((0 + t) / 8)) >>> (((0 + t) % 8) * 8).toUInt64).toUInt8)) (8 * k) 8 =
      (List.range' 0 8).map fun i => (getLaneKs st k).toNat / 256 ^ i % 256 := by
    apply List.ext_getElem
    · simp [slice, ofU8]; omega
    · intro i h1 h2
      simp only [List.length_map, List.length_range'] at h2
      simp only [slice, ofU8, List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range,
        List.getElem_range', Nat.zero_add]
      have e1 : (8 * k + i) / 8 = k := by omega
      have e2 : (8 * k + i) % 8 = i := by omega
      rw [e1, e2, Nat.one_mul, UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
      have hsh : ((i * 8).toUInt64).toNat % 64 = 8 * i := by
        rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega
      rw [hsh, show (256 : Nat) ^ i = 2 ^ (8 * i) by rw [Nat.pow_mul]]
  rw [hs, leNat_digits]
  simp only [Nat.pow_zero, Nat.div_one]
  apply BitVec.eq_of_toNat_eq
  simp [lanesOf]

/-- **The commitment in blocks.** Its four words are the first four lanes of the sponge after the
message `salt ‖ value` in blocks. -/
theorem leWords4_valueCommit (salt value : Bytes) :
    leWords4 (valueCommitBytes salt value) =
      (List.range 4).map (lanesOf (absorbFin 0x2A ((salt ++ value).length / 136) {} (toU8 (salt ++ value)))) := by
  unfold valueCommitBytes
  rw [turboShake_eq, leWords4_squeeze]
  simp [toU8]

/-! ## 3. A block's rate words, bit by bit -/

/-- The padding of a last block holding `v < 136` message bytes, in lane `j`: the domain byte
`0x2A` at byte `v`, `0x80` at byte 135. -/
def padU (v j : Nat) : UInt64 :=
  (if v / 8 = j then (0x2A : UInt8).toUInt64 <<< ((v % 8) * 8).toUInt64 else 0) ^^^
    (if 135 / 8 = j then (0x80 : UInt8).toUInt64 <<< ((135 % 8) * 8).toUInt64 else 0)

/-- Lane `j` of the block the sponge xors in from the message `R`: its first 136 bytes, or all of
it with the padding when it is shorter. -/
def blockWord (R : List UInt8) (j : Nat) : UInt64 :=
  if 136 ≤ R.length then placed (R.take 136) 0 j else placed R 0 j ^^^ padU R.length j

/-- The state the sponge permutes after the block of `R` from state `st`. -/
def blockIn (st : KeccakState) (R : List UInt8) : KeccakState :=
  if 136 ≤ R.length then xorBytesFrom (R.take 136) st 0
  else xorByteKs (xorByteKs (xorBytesFrom R st 0) R.length 0x2A) 135 0x80

theorem blockIn_lane (st : KeccakState) (R : List UInt8) (j : Nat) (hj : j < 25) :
    getLaneKs (blockIn st R) j = getLaneKs st j ^^^ blockWord R j := by
  unfold blockIn blockWord
  by_cases h : 136 ≤ R.length
  · simp only [h, ↓reduceIte]
    exact PanZk.Zkvm.SemVmTranscript.lane_xorBytesFrom _ _ _ (by simp; omega) j hj
  · simp only [h, ↓reduceIte]
    unfold xorByteKs padU
    rw [PanZk.Zkvm.SemVmTranscript.getLane_xorLane _ _ _ _ (by decide) hj,
      PanZk.Zkvm.SemVmTranscript.getLane_xorLane _ _ _ _ (by omega) hj,
      PanZk.Zkvm.SemVmTranscript.lane_xorBytesFrom _ _ _ (by simp; omega) j hj]
    by_cases h1 : R.length / 8 = j <;> by_cases h2 : 135 / 8 = j <;>
      simp [h1, h2, UInt64.xor_assoc]

/-- One block of `absorbFin`. -/
theorem absorbFin_step (st : KeccakState) (R : List UInt8) :
    absorbFin 0x2A (R.length / 136) st R =
      if 136 ≤ R.length then absorbFin 0x2A ((R.length - 136) / 136) (keccakP12 (blockIn st R)) (R.drop 136)
      else keccakP12 (blockIn st R) := by
  by_cases h : 136 ≤ R.length
  · have hk : R.length / 136 = (R.length - 136) / 136 + 1 := by omega
    rw [hk]
    simp only [absorbFin, blockIn, h, ↓reduceIte]
  · have hk : R.length / 136 = 0 := by omega
    rw [hk]
    simp only [absorbFin, blockIn, h, ↓reduceIte]

theorem testBit_byte (b : UInt8) (k : Nat) (hk : 8 ≤ k) : b.toNat.testBit k = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b.toNat_lt (Nat.pow_le_pow_right (by decide) hk))

theorem shlByte_bit (b : UInt8) (q z : Nat) (hz : z < 64) :
    (b.toUInt64 <<< ((q % 8) * 8).toUInt64).toBitVec.getLsbD z =
      (decide (z / 8 = q % 8) && b.toNat.testBit (z % 8)) := by
  have hs : (((q % 8) * 8).toUInt64).toNat = (q % 8) * 8 := by
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  rw [Dsig.Emit.MlDsa.toBitVec_shl64 _ _ (by rw [hs]; omega), BitVec.getLsbD_shiftLeft, hs]
  have hb : ∀ k, b.toUInt64.toBitVec.getLsbD k = b.toNat.testBit k := fun k => by
    show b.toUInt64.toNat.testBit k = _
    simp
  rw [hb]
  by_cases h1 : z / 8 = q % 8
  · have : ¬ z < (q % 8) * 8 := by omega
    simp [hz, this, h1, show z - (q % 8) * 8 = z % 8 by omega]
  · by_cases h2 : z < (q % 8) * 8
    · simp [h2, h1]
    · simp [hz, h2, h1, testBit_byte b (z - (q % 8) * 8) (by omega)]

/-- Bit `z` of lane `j` of bytes placed from byte `p`. -/
theorem placed_bit : ∀ (bs : List UInt8) (p j z : Nat), z < 64 →
    (placed bs p j).toBitVec.getLsbD z =
      (decide (p ≤ 8 * j + z / 8 ∧ 8 * j + z / 8 < p + bs.length) &&
        (bs.getD (8 * j + z / 8 - p) 0).toNat.testBit (z % 8))
  | [], p, j, z, hz => by simp [placed]
  | b :: bs, p, j, z, hz => by
    simp only [placed, UInt64.toBitVec_xor, BitVec.getLsbD_xor, placed_bit bs (p + 1) j z hz]
    have hw : (if p / 8 = j then b.toUInt64 <<< ((p % 8) * 8).toUInt64 else 0).toBitVec.getLsbD z =
        (decide (p = 8 * j + z / 8) && b.toNat.testBit (z % 8)) := by
      by_cases hpj : p / 8 = j
      · rw [ite_eq_left hpj, shlByte_bit b p z hz]
        by_cases he : z / 8 = p % 8
        · have e : p = 8 * j + z / 8 := by omega
          simp only [decide_eq_true he, decide_eq_true e]
        · have e : p ≠ 8 * j + z / 8 := by omega
          simp only [decide_eq_false he, decide_eq_false e]
      · have e : p ≠ 8 * j + z / 8 := by omega
        rw [ite_eq_right hpj]
        simp [e]
    rw [hw]
    simp only [List.length_cons]
    by_cases he : p = 8 * j + z / 8
    · subst he
      simp [show ¬ (8 * j + z / 8 + 1 ≤ 8 * j + z / 8) by omega]
    · by_cases hlt : p < 8 * j + z / 8
      · have e : 8 * j + z / 8 - p = (8 * j + z / 8 - (p + 1)) + 1 := by omega
        simp only [he, decide_false, Bool.false_and, Bool.false_xor, e, List.getD_cons_succ]
        by_cases hin : 8 * j + z / 8 < p + 1 + bs.length
        · simp [hin, show p + 1 ≤ 8 * j + z / 8 by omega, show p ≤ 8 * j + z / 8 by omega,
            show 8 * j + z / 8 < p + (bs.length + 1) by omega]
        · simp [hin, show ¬ 8 * j + z / 8 < p + (bs.length + 1) by omega]
      · simp [he, show ¬ p + 1 ≤ 8 * j + z / 8 by omega, show ¬ p ≤ 8 * j + z / 8 by omega]

/-- Bit `z` of lane `j < 17` of a block. -/
theorem blockWord_bit (R : List UInt8) (j z : Nat) (hj : j < 17) (hz : z < 64) :
    (blockWord R j).toBitVec.getLsbD z =
      ((decide (8 * j + z / 8 < min R.length 136) && (R.getD (8 * j + z / 8) 0).toNat.testBit (z % 8)) ^^
        (decide (R.length < 136 ∧ R.length / 8 = j ∧ z / 8 = R.length % 8) && (0x2A : UInt8).toNat.testBit (z % 8)) ^^
        (decide (R.length < 136 ∧ j = 16 ∧ z / 8 = 7) && (0x80 : UInt8).toNat.testBit (z % 8))) := by
  unfold blockWord
  by_cases h : 136 ≤ R.length
  · simp only [h, ↓reduceIte, placed_bit _ 0 j z hz, List.length_take]
    have h1 : 8 * j + z / 8 < min R.length 136 := by omega
    have h2 : 8 * j + z / 8 < min 136 R.length := by omega
    have h3 : ¬ R.length < 136 := by omega
    have hlt : 8 * j + z / 8 < R.length := by omega
    simp [h1, h2, h3, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
  · simp only [h, ↓reduceIte, UInt64.toBitVec_xor, BitVec.getLsbD_xor, placed_bit _ 0 j z hz, padU]
    have hm : min R.length 136 = R.length := by omega
    rw [hm]
    have hA : (if R.length / 8 = j then (0x2A : UInt8).toUInt64 <<< ((R.length % 8) * 8).toUInt64 else 0).toBitVec.getLsbD z =
        (decide (R.length < 136 ∧ R.length / 8 = j ∧ z / 8 = R.length % 8) && (0x2A : UInt8).toNat.testBit (z % 8)) := by
      by_cases h1 : R.length / 8 = j
      · simp only [h1, ↓reduceIte, shlByte_bit _ _ z hz]
        by_cases h2 : z / 8 = R.length % 8 <;> simp [h2, show R.length < 136 by omega]
      · simp [h1]
    have hB : (if 135 / 8 = j then (0x80 : UInt8).toUInt64 <<< ((135 % 8) * 8).toUInt64 else 0).toBitVec.getLsbD z =
        (decide (R.length < 136 ∧ j = 16 ∧ z / 8 = 7) && (0x80 : UInt8).toNat.testBit (z % 8)) := by
      by_cases h1 : j = 16
      · subst h1
        simp only [show 135 / 8 = 16 from rfl, ↓reduceIte, shlByte_bit _ 135 z hz]
        by_cases h2 : z / 8 = 7 <;> simp [h2, show R.length < 136 by omega]
      · simp [show 135 / 8 ≠ j by omega, h1]
    rw [hA, hB]
    simp

/-- Lanes `17 .. 24` of a block are zero. -/
theorem blockWord_high (R : List UInt8) (j : Nat) (hj : 17 ≤ j) : blockWord R j = 0 := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro z hz
  unfold blockWord padU
  by_cases h : 136 ≤ R.length
  · simp only [h, ↓reduceIte, placed_bit _ 0 j z hz, List.length_take]
    simp [show ¬ 8 * j + z / 8 < min 136 R.length by omega]
  · simp only [h, ↓reduceIte, UInt64.toBitVec_xor, BitVec.getLsbD_xor, placed_bit _ 0 j z hz]
    simp [show ¬ 8 * j + z / 8 < R.length by omega, show R.length / 8 ≠ j by omega,
      show 135 / 8 ≠ j by omega]

/-! ## 4. Stream bits -/

/-- Bit `n` of the stream at cell `c`: bit `n % 64` of its word `n / 64`, the words of the cells
`c, c + 1, ..` in order. -/
def sbit (mem : Heap) (c : BitVec 64) (n : Nat) : Bool :=
  (if n / 64 % 2 = 0 then (mem (c + BitVec.ofNat 64 (n / 128))).1
   else (mem (c + BitVec.ofNat 64 (n / 128))).2).getLsbD (n % 64)

theorem sbit_next (mem : Heap) (c : BitVec 64) (n : Nat) : sbit mem (c + 1#64) n = sbit mem c (n + 128) := by
  unfold sbit
  have h1 : (n + 128) / 64 % 2 = n / 64 % 2 := by omega
  have h2 : (n + 128) / 128 = n / 128 + 1 := by omega
  have h3 : (n + 128) % 64 = n % 64 := by omega
  rw [h1, h2, h3, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm (1#64)]

theorem streamByte_bit (mem : Heap) (c : BitVec 64) (i k : Nat) (hk : k < 8) :
    (streamByte mem c i).testBit k = sbit mem c (8 * i + k) := by
  unfold streamByte byteOf sbit
  have h1 : (8 * i + k) / 64 % 2 = 0 ↔ i % 16 < 8 := by omega
  have h2 : (8 * i + k) / 128 = i / 16 := by omega
  have h3 : (8 * i + k) % 64 = 8 * (i % 8) + k := by omega
  rw [h2, h3, show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  simp only [hk, decide_true, Bool.true_and]
  by_cases h : i % 16 < 8
  · simp only [h, ↓reduceIte, h1.mpr h]
    rw [Nat.add_comm k]; rfl
  · simp only [h, ↓reduceIte, show ¬ (8 * i + k) / 64 % 2 = 0 from fun e => h (h1.mp e)]
    rw [Nat.add_comm k]; rfl

/-- The word `w` is bits `a .. a + 64` of `B`. -/
def Win (B : Nat → Bool) (a : Nat) (w : BitVec 64) : Prop := ∀ z < 64, w.getLsbD z = B (a + z)

/-- Little-endian natural of `k` bits of bit stream `B` starting at `a`. -/
def winNat (B : Nat → Bool) : Nat → Nat → Nat
  | _, 0 => 0
  | a, k + 1 => (if B a then 1 else 0) + 2 * winNat B (a + 1) k

private theorem winNat_testBit (B : Nat → Bool) :
    ∀ (k a z : Nat), z < k → (winNat B a k).testBit z = B (a + z)
  | 0, _, _, hz => absurd hz (Nat.not_lt_zero _)
  | k + 1, a, 0, _ => by
    simp only [winNat, Nat.add_zero]
    cases B a <;> simp [Nat.testBit_zero]
  | k + 1, a, z + 1, hz => by
    simp only [winNat]
    have ih := winNat_testBit B k (a + 1) z (by omega)
    rw [show a + (z + 1) = a + 1 + z by omega, ← ih]
    cases B a with
    | false =>
      rw [if_neg Bool.false_ne_true, Nat.zero_add, Nat.testBit_succ,
        show 2 * winNat B (a + 1) k / 2 = winNat B (a + 1) k by omega]
    | true =>
      rw [if_pos rfl, Nat.testBit_succ,
        show (1 + 2 * winNat B (a + 1) k) / 2 = winNat B (a + 1) k by omega]

/-- The 64-bit window word of bit stream `B` starting at bit `a`. -/
def winWord (B : Nat → Bool) (a : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (winNat B a 64)

theorem win_winWord (B : Nat → Bool) (a : Nat) : Win B a (winWord B a) := by
  intro z hz
  rw [winWord, BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit_mod_two_pow,
    decide_eq_true hz, Bool.true_and]
  exact winNat_testBit B 64 a z hz

theorem funnel_win {B : Nat → Bool} {a : Nat} {x y : BitVec 64} (hx : Win B a x) (hy : Win B (a + 64) y)
    (c : Nat) (hc0 : 0 < c) (hc : c < 64) : Win B (a + c) ((x >>> c) ||| (y <<< (64 - c))) := by
  intro z hz
  rw [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
  by_cases h : c + z < 64
  · rw [hx _ h]
    simp [show z < 64 - c by omega, Nat.add_assoc]
  · rw [BitVec.getLsbD_of_ge x _ (by omega), hy _ (by omega)]
    simp [hz, show ¬ z < 64 - c by omega]
    congr 1; omega

theorem funnel_winWord (B : Nat → Bool) (a c : Nat) (hc0 : 0 < c) (hc : c < 64) :
    Win B (a + c) ((winWord B a >>> c) ||| (winWord B (a + 64) <<< (64 - c))) :=
  funnel_win (win_winWord B a) (win_winWord B (a + 64)) c hc0 hc

/-! ## 5. Gadgets -/

theorem getD_mem {α : Type} (l : List α) (d : α) (n : Nat) (h : n < l.length) : l.getD n d ∈ l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; exact List.getElem_mem h

/-- A mask as a word, a word as a mask (bit `0` is the condition). -/
def asU (w : W .mask) : W .u64 := ⟨w.id⟩
def asM (w : W .u64) : W .mask := ⟨w.id⟩

/-- The `m` cells from `a`: their words in stream order. -/
def readCellsW (one : W .u64) : W .u64 → Nat → SemM (List (W .u64))
  | _, 0 => pure []
  | a, m + 1 => do
    let (x, y) ← consReadW a.toConsPtr
    let a' ← addW a one
    let rest ← readCellsW one a' m
    pure (x :: y :: rest)

theorem bwp_readCellsW {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {V : Nat → BitVec 64} {g : W .mask} {one : W .u64} (hone : V one.id = 1#64) :
    ∀ (m : Nat) (a : W .u64) (n : Nat) (es : ESt), one.id < n → a.id < n →
      SemBWP mem sponge CallOk V g true n es (readCellsW one a m) (fun out n' _ =>
        n ≤ n' ∧ out.length = 2 * m ∧ (∀ w ∈ out, w.id < n') ∧
        ∀ u < 2 * m, Win (sbit mem (V a.id)) (64 * u) (V (out.getD u ⟨0⟩).id))
  | 0, a, n, es, _, _ => SemBWP.pure fun _ _ _ => ⟨Nat.le_refl _, rfl, by simp, fun u hu => absurd hu (by omega)⟩
  | m + 1, a, n, es, h1, ha => by
    simp only [readCellsW]
    refine (bwp_consReadW (p := a.toConsPtr) ha).step ?_
    intro xy n1 es1 _ ⟨hn1, hx, hy, hxyT, _⟩
    obtain ⟨hxv, hyv⟩ := hxyT rfl
    refine (SemBWP.of_semWP (wp_addW (by omega) (by omega))).step ?_
    intro a' n2 es2 _ ⟨hn2, ha', _, ha'v⟩
    refine (bwp_readCellsW hone m a' n2 es2 (by omega) ha').step ?_
    intro rest n3 es3 _ ⟨hn3, hlen, hids, hwin⟩
    refine SemBWP.pure fun _ _ _ => ⟨by omega, by simp [hlen]; omega, ?_, ?_⟩
    · intro w hw
      simp only [List.mem_cons] at hw
      rcases hw with rfl | rfl | hw
      · omega
      · omega
      · exact hids w hw
    · intro u hu z hz
      have hc : V a'.id = V a.id + 1#64 := by rw [ha'v, hone]
      match u, hu with
      | 0, _ =>
        change (V xy.1.id).getLsbD z = _
        rw [hxv]
        simp [sbit, show z / 64 = 0 by omega, show z / 128 = 0 by omega, show z % 64 = z by omega]
        rfl
      | 1, _ =>
        change (V xy.2.id).getLsbD z = _
        rw [hyv]
        simp [sbit, show (64 + z) / 64 = 1 by omega, show (64 + z) / 128 = 0 by omega,
          show (64 + z) % 64 = z by omega]
        rfl
      | u + 2, hu =>
        simp only [List.getD_cons_succ]
        rw [hwin u (by omega) z hz, hc, sbit_next]
        congr 1; omega

/-- The funnel shift of the word pair `(x, y)` by `c` bits (`0 < c ≤ 64`). -/
def funnelW (c : Nat) (x y : W .u64) : SemM (W .u64) :=
  if c = 64 then pure y else do
    let a ← shrW x (UInt8.ofNat c)
    let b ← shlW y (UInt8.ofNat (64 - c))
    orW a b

theorem bwp_funnelW {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt} {B : Nat → Bool} {a c : Nat}
    {x y : W .u64} (hc0 : 0 < c) (hc : c ≤ 64) (hx : x.id < n) (hy : y.id < n)
    (hwx : Win B a (V x.id)) (hwy : Win B (a + 64) (V y.id)) :
    SemBWP mem sponge CallOk V g gVal n es (funnelW c x y) (fun f n' _ =>
      n ≤ n' ∧ f.id < n' ∧ Win B (a + c) (V f.id)) := by
  unfold funnelW
  by_cases h64 : c = 64
  · subst h64
    simp only [↓reduceIte]
    exact SemBWP.pure fun _ _ _ => ⟨Nat.le_refl _, hy, hwy⟩
  · simp only [h64, ↓reduceIte]
    refine (SemBWP.of_semWP (wp_shrW hx)).step ?_
    intro s1 n1 _ _ ⟨hn1, hs1, _, hs1v⟩
    refine (SemBWP.of_semWP (wp_shlW (by omega))).step ?_
    intro s2 n2 _ _ ⟨hn2, hs2, _, hs2v⟩
    refine (SemBWP.of_semWP (wp_orW (by omega) (by omega))).weaken ?_
    intro f n3 _ _ ⟨hn3, hf, _, hfv⟩
    refine ⟨by omega, hf, ?_⟩
    rw [hfv, hs1v, hs2v]
    have e1 : (UInt8.ofNat c).toNat = c := by simp; omega
    have e2 : (UInt8.ofNat (64 - c)).toNat = 64 - c := by simp; omega
    rw [e1, e2]
    exact funnel_win hwx hwy c hc0 (by omega)

/-- One stage of the funnel shifter: word `u` becomes the funnel of words `u, u + 1` by `c` bits
when bit `0` of `b` is set. -/
def stageW (b : W .mask) (c : Nat) : List (W .u64) → SemM (List (W .u64))
  | x :: y :: rest => do
    let f ← funnelW c x y
    let z ← muxW b f x
    let zs ← stageW b c (y :: rest)
    pure (z :: zs)
  | _ => pure []

theorem bwp_stageW {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {B : Nat → Bool} {b : W .mask} {c : Nat}
    (hc0 : 0 < c) (hc : c ≤ 64) :
    ∀ (xs : List (W .u64)) (a n : Nat) (es : ESt), b.id < n → (∀ w ∈ xs, w.id < n) →
      (∀ u < xs.length, Win B (a + 64 * u) (V (xs.getD u ⟨0⟩).id)) →
      SemBWP mem sponge CallOk V g gVal n es (stageW b c xs) (fun out n' _ =>
        n ≤ n' ∧ out.length = xs.length - 1 ∧ (∀ w ∈ out, w.id < n') ∧
        ∀ u < xs.length - 1,
          Win B (a + (if (V b.id).getLsbD 0 then c else 0) + 64 * u) (V (out.getD u ⟨0⟩).id))
  | [], a, n, es, _, _, _ => SemBWP.pure fun _ _ _ => ⟨Nat.le_refl _, rfl, by simp, fun u hu => absurd hu (by simp)⟩
  | [_], a, n, es, _, _, _ => SemBWP.pure fun _ _ _ => ⟨Nat.le_refl _, rfl, by simp, fun u hu => absurd hu (by simp)⟩
  | x :: y :: rest, a, n, es, hb, hids, hwin => by
    simp only [stageW]
    have hx : x.id < n := hids x (by simp)
    have hy : y.id < n := hids y (by simp)
    have hwx : Win B a (V x.id) := by simpa using hwin 0 (by simp)
    have hwy : Win B (a + 64) (V y.id) := by simpa using hwin 1 (by simp)
    refine (bwp_funnelW hc0 hc hx hy hwx hwy).step ?_
    intro f n1 _ _ ⟨hn1, hf, hfw⟩
    refine (SemBWP.of_semWP (wp_muxW (by omega) hf (by omega))).step ?_
    intro z n2 es2 _ ⟨hn2, hz, _, hzv⟩
    refine (bwp_stageW hc0 hc (y :: rest) (a + 64) n2 es2 (by omega)
      (fun w hw => by have := hids w (List.mem_cons_of_mem _ hw); omega)
      (fun u hu => by
        have := hwin (u + 1) (by simp at hu ⊢; omega)
        simp only [List.getD_cons_succ] at this
        rw [show a + 64 + 64 * u = a + 64 * (u + 1) by omega]; exact this)).step ?_
    intro zs n3 es3 _ ⟨hn3, hlen, hzs, hzw⟩
    refine SemBWP.pure fun _ _ _ => ⟨by omega, by simp [hlen], ?_, ?_⟩
    · intro w hw
      simp only [List.mem_cons] at hw
      rcases hw with rfl | hw
      · omega
      · exact hzs w hw
    · intro u hu
      match u with
      | 0 =>
        simp only [List.getD_cons_zero, Nat.mul_zero, Nat.add_zero]
        rw [hzv]
        by_cases hbit : (V b.id).getLsbD 0 <;> simp only [hbit, ↓reduceIte]
        · exact hfw
        · exact hwx
      | u + 1 =>
        simp only [List.getD_cons_succ]
        have := hzw u (by simp at hu ⊢; omega)
        rw [show a + (if (V b.id).getLsbD 0 then c else 0) + 64 * (u + 1) =
          a + 64 + (if (V b.id).getLsbD 0 then c else 0) + 64 * u by omega]
        exact this

theorem shifts_eq : ∀ t < 16,
    (if t.testBit 3 then 64 else 0) + (if t.testBit 2 then 32 else 0) + (if t.testBit 1 then 16 else 0) +
      (if t.testBit 0 then 8 else 0) = 8 * t := by decide

/-- The `2 m - 4` words of the stream at cell `c` from byte `o < 16`, from its `m` cells. -/
def alignCellsW (m : Nat) (one o c : W .u64) : SemM (List (W .u64)) := do
  let ws ← readCellsW one c m
  let o3 ← shrW o 3
  let o2 ← shrW o 2
  let o1 ← shrW o 1
  let x1 ← stageW (asM o3) 64 ws
  let x2 ← stageW (asM o2) 32 x1
  let x3 ← stageW (asM o1) 16 x2
  stageW (asM o) 8 x3

/-- The 18 words of the stream at cell `c` from byte `o < 16`. -/
def alignW (one o c : W .u64) : SemM (List (W .u64)) := alignCellsW 11 one o c

theorem bwp_alignCellsW {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {V : Nat → BitVec 64} {g : W .mask} {n : Nat} {es : ESt} {one o c : W .u64} (m : Nat)
    (hone : V one.id = 1#64) (h1 : one.id < n) (ho : o.id < n) (hc : c.id < n) (hol : (V o.id).toNat < 16) :
    SemBWP mem sponge CallOk V g true n es (alignCellsW m one o c) (fun out n' _ =>
      n ≤ n' ∧ out.length = 2 * m - 4 ∧ (∀ w ∈ out, w.id < n') ∧
      ∀ u < 2 * m - 4, Win (sbit mem (V c.id)) (8 * (V o.id).toNat + 64 * u) (V (out.getD u ⟨0⟩).id)) := by
  unfold alignCellsW
  refine (bwp_readCellsW hone m c n es h1 hc).step ?_
  intro ws n1 _ _ ⟨hn1, hlen1, hid1, hw1⟩
  refine (SemBWP.of_semWP (wp_shrW (by omega))).step ?_
  intro o3 n2 _ _ ⟨hn2, ho3, _, ho3v⟩
  refine (SemBWP.of_semWP (wp_shrW (by omega))).step ?_
  intro o2 n3 _ _ ⟨hn3, ho2, _, ho2v⟩
  refine (SemBWP.of_semWP (wp_shrW (by omega))).step ?_
  intro o1 n4 es4 _ ⟨hn4, ho1, _, ho1v⟩
  refine (bwp_stageW (B := sbit mem (V c.id)) (b := asM o3) (by decide) (by decide) ws 0 n4 es4 (by show o3.id < n4; omega)
    (fun w hw => by have := hid1 w hw; omega) (fun u hu => by
      rw [Nat.zero_add]; exact hw1 u (by omega))).step ?_
  intro x1 n5 es5 _ ⟨hn5, hlen2, hid2, hw2⟩
  refine (bwp_stageW (B := sbit mem (V c.id)) (b := asM o2) (by decide) (by decide) x1 _ n5 es5 (by show o2.id < n5; omega)
    (fun w hw => by have := hid2 w hw; omega) (fun u hu => hw2 u (by omega))).step ?_
  intro x2 n6 es6 _ ⟨hn6, hlen3, hid3, hw3⟩
  refine (bwp_stageW (B := sbit mem (V c.id)) (b := asM o1) (by decide) (by decide) x2 _ n6 es6 (by show o1.id < n6; omega)
    (fun w hw => by have := hid3 w hw; omega) (fun u hu => hw3 u (by omega))).step ?_
  intro x3 n7 es7 _ ⟨hn7, hlen4, hid4, hw4⟩
  refine (bwp_stageW (B := sbit mem (V c.id)) (b := asM o) (by decide) (by decide) x3 _ n7 es7 (by show o.id < n7; omega)
    (fun w hw => by have := hid4 w hw; omega) (fun u hu => hw4 u (by omega))).weaken ?_
  intro out n8 _ _ ⟨hn8, hlen5, hid5, hw5⟩
  refine ⟨by omega, by omega, hid5, fun u hu => ?_⟩
  have h := hw5 u (by omega)
  have hb3 : (V (asM o3).id).getLsbD 0 = (V o.id).toNat.testBit 3 := by
    show (V o3.id).getLsbD 0 = _; rw [ho3v]; simp; rfl
  have hb2 : (V (asM o2).id).getLsbD 0 = (V o.id).toNat.testBit 2 := by
    show (V o2.id).getLsbD 0 = _; rw [ho2v]; simp; rfl
  have hb1 : (V (asM o1).id).getLsbD 0 = (V o.id).toNat.testBit 1 := by
    show (V o1.id).getLsbD 0 = _; rw [ho1v]; simp; rfl
  have hb0 : (V (asM o).id).getLsbD 0 = (V o.id).toNat.testBit 0 := rfl
  rw [hb3, hb2, hb1, hb0] at h
  have hs := shifts_eq (V o.id).toNat hol
  rw [show 0 + (if (V o.id).toNat.testBit 3 = true then 64 else 0) + (if (V o.id).toNat.testBit 2 = true then 32 else 0) +
      (if (V o.id).toNat.testBit 1 = true then 16 else 0) + (if (V o.id).toNat.testBit 0 = true then 8 else 0) + 64 * u =
      8 * (V o.id).toNat + 64 * u by omega] at h
  exact h

theorem bwp_alignW {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {V : Nat → BitVec 64} {g : W .mask} {n : Nat} {es : ESt} {one o c : W .u64}
    (hone : V one.id = 1#64) (h1 : one.id < n) (ho : o.id < n) (hc : c.id < n) (hol : (V o.id).toNat < 16) :
    SemBWP mem sponge CallOk V g true n es (alignW one o c) (fun out n' _ =>
      n ≤ n' ∧ out.length = 18 ∧ (∀ w ∈ out, w.id < n') ∧
      ∀ u < 18, Win (sbit mem (V c.id)) (8 * (V o.id).toNat + 64 * u) (V (out.getD u ⟨0⟩).id)) :=
  bwp_alignCellsW 11 hone h1 ho hc hol

/-! ## 6. Masks, padding, the permutation -/

theorem maskOf_bit (b : Bool) (z : Nat) (hz : z < 64) : (maskOf b).getLsbD z = b := by
  cases b
  · show (0#64).getLsbD z = false; simp
  · show (BitVec.allOnes 64).getLsbD z = true; rw [BitVec.getLsbD_allOnes]; simp [hz]

theorem mux_shift (b : Bool) (x : BitVec 64) (k : Nat) : (if b then x <<< k else x) = x <<< (if b then k else 0) := by
  cases b <;> simp

theorem shifts3_eq : ∀ t < 8,
    (if t.testBit 0 then 8 else 0) + (if t.testBit 1 then 16 else 0) + (if t.testBit 2 then 32 else 0) = 8 * t := by
  decide

/-- The mask of the low `s` bytes of a word (`s < 8`), from `s` and its shifts `s1 = s >>> 1`,
`s2 = s >>> 2`: all ones shifted left a stage per bit of `s`, complemented. -/
def lowMaskW (s s1 s2 : W .u64) : SemM (W .u64) := do
  let x0 ← constW (BitVec.allOnes 64)
  let x0' ← shlW x0 8
  let x1 ← muxW (asM s) x0' x0
  let x1' ← shlW x1 16
  let x2 ← muxW (asM s1) x1' x1
  let x2' ← shlW x2 32
  let x3 ← muxW (asM s2) x2' x2
  notW x3

/-- From the byte count `s = v % 8` of the boundary lane: the mask of its low `s` bytes, and the
domain byte `0x2A` at its byte `s`. -/
def maskConstsW (s : W .u64) : SemM (W .u64 × W .u64) := do
  let s1 ← shrW s 1
  let s2 ← shrW s 2
  let pm ← lowMaskW s s1 s2
  let y0 ← constW 0x2A#64
  let y0' ← shlW y0 8
  let y1 ← muxW (asM s) y0' y0
  let y1' ← shlW y1 16
  let y2 ← muxW (asM s1) y1' y1
  let y2' ← shlW y2 32
  let y3 ← muxW (asM s2) y2' y2
  pure (pm, y3)

theorem shift_chain (x : BitVec 64) (t : Nat) (ht : t < 8) :
    (((x <<< (if t.testBit 0 then 8 else 0)) <<< (if t.testBit 1 then 16 else 0)) <<<
      (if t.testBit 2 then 32 else 0)) = x <<< (8 * t) := by
  rw [← BitVec.shiftLeft_add, ← BitVec.shiftLeft_add, ← Nat.add_assoc, shifts3_eq t ht]

/-- Three stages of a left shift by `8`, `16` and `32` bits, each taken when one bit of `t < 8`
is set, shift by `8 t`. -/
theorem shift_stages (V : Nat → BitVec 64) (t : Nat) (ht : t < 8) (b0 b1 b2 : Nat)
    (hb0 : (V b0).getLsbD 0 = t.testBit 0) (hb1 : (V b1).getLsbD 0 = t.testBit 1)
    (hb2 : (V b2).getLsbD 0 = t.testBit 2) (x : BitVec 64) (w0 w0' w1 w1' w2 w2' w3 : Nat)
    (h0 : V w0 = x) (h0' : V w0' = V w0 <<< (8 : UInt8).toNat)
    (h1 : V w1 = (if (V b0).getLsbD 0 then V w0' else V w0)) (h1' : V w1' = V w1 <<< (16 : UInt8).toNat)
    (h2 : V w2 = (if (V b1).getLsbD 0 then V w1' else V w1)) (h2' : V w2' = V w2 <<< (32 : UInt8).toNat)
    (h3 : V w3 = (if (V b2).getLsbD 0 then V w2' else V w2)) :
    V w3 = x <<< (8 * t) := by
  rw [h3, h2', h2, h1', h1, h0', h0, hb0, hb1, hb2, show (8 : UInt8).toNat = 8 from rfl,
    show (16 : UInt8).toNat = 16 from rfl, show (32 : UInt8).toNat = 32 from rfl, mux_shift, mux_shift,
    mux_shift, ← shift_chain x _ ht]

theorem bwp_lowMaskW {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt} {s s1 s2 : W .u64}
    (hs : s.id < n) (hs1 : s1.id < n) (hs2 : s2.id < n) (hsl : (V s.id).toNat < 8)
    (hb1 : (V s1.id).getLsbD 0 = (V s.id).toNat.testBit 1) (hb2 : (V s2.id).getLsbD 0 = (V s.id).toNat.testBit 2) :
    SemBWP mem sponge CallOk V g gVal n es (lowMaskW s s1 s2) (fun out n' _ =>
      n ≤ n' ∧ out.id < n' ∧ ∀ z < 64, (V out.id).getLsbD z = decide (z < 8 * (V s.id).toNat)) := by
  unfold lowMaskW
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro x0 n3 _ _ ⟨hn3, hx0, _, hx0v⟩
  refine (SemBWP.of_semWP (wp_shlW hx0)).step ?_
  intro x0' n4 _ _ ⟨hn4, hx0', _, hx0'v⟩
  refine (SemBWP.of_semWP (wp_muxW (c := asM s) (by show s.id < n4; omega) hx0' (by omega))).step ?_
  intro x1 n5 _ _ ⟨hn5, hx1, _, hx1v⟩
  refine (SemBWP.of_semWP (wp_shlW hx1)).step ?_
  intro x1' n6 _ _ ⟨hn6, hx1', _, hx1'v⟩
  refine (SemBWP.of_semWP (wp_muxW (c := asM s1) (by show s1.id < n6; omega) hx1' (by omega))).step ?_
  intro x2 n7 _ _ ⟨hn7, hx2, _, hx2v⟩
  refine (SemBWP.of_semWP (wp_shlW hx2)).step ?_
  intro x2' n8 _ _ ⟨hn8, hx2', _, hx2'v⟩
  refine (SemBWP.of_semWP (wp_muxW (c := asM s2) (by show s2.id < n8; omega) hx2' (by omega))).step ?_
  intro x3 n9 _ _ ⟨hn9, hx3, _, hx3v⟩
  refine (SemBWP.of_semWP (wp_notW hx3)).weaken ?_
  intro pm n10 _ _ ⟨hn10, hpm, _, hpmv⟩
  have hx3e := shift_stages V _ hsl (asM s).id (asM s1).id (asM s2).id rfl hb1 hb2 _ x0.id x0'.id x1.id x1'.id
    x2.id x2'.id x3.id hx0v hx0'v hx1v hx1'v hx2v hx2'v hx3v
  refine ⟨by omega, hpm, fun z hz => ?_⟩
  rw [hpmv, hx3e, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_allOnes]
  by_cases h1 : z < 8 * (V s.id).toNat
  · simp [hz, h1]
  · simp [hz, h1]; omega

theorem bwp_maskConstsW {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt} {s : W .u64}
    (hs : s.id < n) (hsl : (V s.id).toNat < 8) :
    SemBWP mem sponge CallOk V g gVal n es (maskConstsW s) (fun out n' _ =>
      n ≤ n' ∧ out.1.id < n' ∧ out.2.id < n' ∧
      (∀ z < 64, (V out.1.id).getLsbD z = decide (z < 8 * (V s.id).toNat)) ∧
      (∀ z < 64, (V out.2.id).getLsbD z =
        (decide (z / 8 = (V s.id).toNat) && (0x2A : UInt8).toNat.testBit (z % 8)))) := by
  unfold maskConstsW
  refine (SemBWP.of_semWP (wp_shrW hs)).step ?_
  intro s1 n1 _ _ ⟨hn1, hs1, _, hs1v⟩
  refine (SemBWP.of_semWP (wp_shrW (by omega))).step ?_
  intro s2 n2 _ _ ⟨hn2, hs2, _, hs2v⟩
  have b1 : (V s1.id).getLsbD 0 = (V s.id).toNat.testBit 1 := by rw [hs1v]; simp; rfl
  have b2 : (V s2.id).getLsbD 0 = (V s.id).toNat.testBit 2 := by rw [hs2v]; simp; rfl
  refine (bwp_lowMaskW (by omega) (by omega) hs2 hsl b1 b2).step ?_
  intro pm n10 _ _ ⟨hn10, hpm, hpmv⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro y0 n11 _ _ ⟨hn11, hy0, _, hy0v⟩
  refine (SemBWP.of_semWP (wp_shlW hy0)).step ?_
  intro y0' n12 _ _ ⟨hn12, hy0', _, hy0'v⟩
  refine (SemBWP.of_semWP (wp_muxW (c := asM s) (by show s.id < n12; omega) hy0' (by omega))).step ?_
  intro y1 n13 _ _ ⟨hn13, hy1, _, hy1v⟩
  refine (SemBWP.of_semWP (wp_shlW hy1)).step ?_
  intro y1' n14 _ _ ⟨hn14, hy1', _, hy1'v⟩
  refine (SemBWP.of_semWP (wp_muxW (c := asM s1) (by show s1.id < n14; omega) hy1' (by omega))).step ?_
  intro y2 n15 _ _ ⟨hn15, hy2, _, hy2v⟩
  refine (SemBWP.of_semWP (wp_shlW hy2)).step ?_
  intro y2' n16 _ _ ⟨hn16, hy2', _, hy2'v⟩
  refine (SemBWP.of_semWP (wp_muxW (c := asM s2) (by show s2.id < n16; omega) hy2' (by omega))).step ?_
  intro y3 n17 _ _ ⟨hn17, hy3, _, hy3v⟩
  refine SemBWP.pure fun _ _ _ => ?_
  have hy3e := shift_stages V _ hsl (asM s).id (asM s1).id (asM s2).id rfl b1 b2 _ y0.id y0'.id y1.id y1'.id
    y2.id y2'.id y3.id hy0v hy0'v hy1v hy1'v hy2v hy2'v hy3v
  refine ⟨by omega, (by omega : pm.id < n17), hy3, hpmv, fun z hz => ?_⟩
  show (V y3.id).getLsbD z = _
  rw [hy3e, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat]
  by_cases h1 : z < 8 * (V s.id).toNat
  · simp [h1, show z / 8 ≠ (V s.id).toNat by omega]
  · by_cases h2 : z / 8 = (V s.id).toNat
    · simp [hz, h1, h2, show z - 8 * (V s.id).toNat = z % 8 by omega, show z % 8 < 64 by omega]
    · have h3 : 8 ≤ z - 8 * (V s.id).toNat := by omega
      have : Nat.testBit 42 (z - 8 * (V s.id).toNat) = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 42 < 2 ^ 8) (Nat.pow_le_pow_right (by decide) h3))
      simp [hz, h1, h2, this]

/-- Lane `j` of a block from the message word `a`: its bytes below the byte count `v` (`v / 8` is
`b`, `pm` the mask of the boundary lane), the domain byte after them (`pd`), and in lane 16 the
byte `0x80` of a last block (`last`, `top`). -/
def maskLaneW (b pm pd last top : W .u64) (a : W .u64) (j : Nat) : SemM (W .u64) := do
  let jc ← constW (BitVec.ofNat 64 j)
  let lt ← ltW jc b
  let eq ← eqW jc b
  let em ← andW (asU eq) pm
  let m ← orW (asU lt) em
  let am ← andW a m
  let ep ← andW (asU eq) pd
  let w ← xorW am ep
  if j = 16 then do
    let t ← andW last top
    xorW w t
  else pure w

/-- The bits the lane computes. -/
def laneBits (v : Nat) (isLast : Bool) (A : BitVec 64) (j z : Nat) : Bool :=
  (decide (8 * j + z / 8 < v) && A.getLsbD z) ^^
    (decide (v / 8 = j ∧ z / 8 = v % 8) && (0x2A : UInt8).toNat.testBit (z % 8)) ^^
    (decide (j = 16) && isLast && decide (z / 8 = 7) && (0x80 : UInt8).toNat.testBit (z % 8))

/-- The word `0x80` in the top byte. -/
def topWord : BitVec 64 := (0x80 : UInt64).toBitVec <<< 56

theorem topWord_bit (z : Nat) (hz : z < 64) :
    topWord.getLsbD z = (decide (z / 8 = 7) && (0x80 : UInt8).toNat.testBit (z % 8)) := by
  have : ∀ z < 64, topWord.getLsbD z = (decide (z / 8 = 7) && (0x80 : UInt8).toNat.testBit (z % 8)) := by decide
  exact this z hz

theorem bwp_maskLaneW {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {b pm pd last top a : W .u64} {j v : Nat} {isLast : Bool} (hj : j < 17) (hv : v ≤ 136)
    (hb : b.id < n) (hpm : pm.id < n) (hpd : pd.id < n) (hlast : last.id < n) (htop : top.id < n) (ha : a.id < n)
    (hbv : V b.id = BitVec.ofNat 64 (v / 8))
    (hpmv : ∀ z < 64, (V pm.id).getLsbD z = decide (z < 8 * (v % 8)))
    (hpdv : ∀ z < 64, (V pd.id).getLsbD z = (decide (z / 8 = v % 8) && (0x2A : UInt8).toNat.testBit (z % 8)))
    (hlastv : V last.id = maskOf isLast) (htopv : V top.id = topWord) :
    SemBWP mem sponge CallOk V g gVal n es (maskLaneW b pm pd last top a j) (fun out n' _ =>
      n ≤ n' ∧ out.id < n' ∧ ∀ z < 64, (V out.id).getLsbD z = laneBits v isLast (V a.id) j z) := by
  unfold maskLaneW
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro jc n1 _ _ ⟨hn1, hjc, _, hjcv⟩
  refine (SemBWP.of_semWP (wp_ltW hjc (by omega))).step ?_
  intro lt n2 _ _ ⟨hn2, hlt, _, hltv⟩
  refine (SemBWP.of_semWP (wp_eqW (by omega) (by omega))).step ?_
  intro eq n3 _ _ ⟨hn3, heq, _, heqv⟩
  refine (SemBWP.of_semWP (wp_andW (α := .u64) heq (by omega))).step ?_
  intro em n4 _ _ ⟨hn4, hem, _, hemv⟩
  refine (SemBWP.of_semWP (wp_orW (α := .u64) (by show lt.id < n4; omega) hem)).step ?_
  intro m n5 _ _ ⟨hn5, hm, _, hmv⟩
  refine (SemBWP.of_semWP (wp_andW (by omega) hm)).step ?_
  intro am n6 _ _ ⟨hn6, ham, _, hamv⟩
  refine (SemBWP.of_semWP (wp_andW (α := .u64) (by show eq.id < n6; omega) (by omega))).step ?_
  intro ep n7 _ _ ⟨hn7, hep, _, hepv⟩
  refine (SemBWP.of_semWP (wp_xorW (by omega) hep)).step ?_
  intro w n8 es8 _ ⟨hn8, hw, _, hwv⟩
  have hjN : (V jc.id).toNat = j := by rw [hjcv, BitVec.toNat_ofNat]; omega
  have hbN : (V b.id).toNat = v / 8 := by rw [hbv, BitVec.toNat_ofNat]; omega
  have hltb : V (asU lt).id = maskOf (decide (j < v / 8)) := by
    show V lt.id = _; rw [hltv, hjN, hbN]
  have heqb : V (asU eq).id = maskOf (decide (j = v / 8)) := by
    show V eq.id = _; rw [heqv]
    congr 1
    apply decide_eq_decide.mpr
    constructor
    · intro h; have := congrArg BitVec.toNat h; rw [hjN, hbN] at this; exact this
    · intro h; apply BitVec.eq_of_toNat_eq; rw [hjN, hbN]; exact h
  have hwbits : ∀ z < 64, (V w.id).getLsbD z =
      ((decide (8 * j + z / 8 < v) && (V a.id).getLsbD z) ^^
        (decide (v / 8 = j ∧ z / 8 = v % 8) && (0x2A : UInt8).toNat.testBit (z % 8))) := by
    intro z hz
    rw [hwv, BitVec.getLsbD_xor, hamv, BitVec.getLsbD_and, hmv, BitVec.getLsbD_or, hemv, BitVec.getLsbD_and,
      hepv, BitVec.getLsbD_and, hltb, heqb, maskOf_bit _ _ hz, maskOf_bit _ _ hz, hpmv z hz, hpdv z hz]
    have hm : (decide (j < v / 8) || (decide (j = v / 8) && decide (z < 8 * (v % 8)))) =
        decide (8 * j + z / 8 < v) := by
      by_cases h1 : j < v / 8
      · simp [h1, show 8 * j + z / 8 < v by omega]
      · by_cases h2 : j = v / 8
        · subst h2
          by_cases h3 : z < 8 * (v % 8)
          · simp [h3, show 8 * (v / 8) + z / 8 < v by omega]
          · simp [h3, show ¬ 8 * (v / 8) + z / 8 < v by omega]
        · simp [h1, h2, show ¬ 8 * j + z / 8 < v by omega]
    have he : (decide (j = v / 8) && (decide (z / 8 = v % 8) && (0x2A : UInt8).toNat.testBit (z % 8))) =
        (decide (v / 8 = j ∧ z / 8 = v % 8) && (0x2A : UInt8).toNat.testBit (z % 8)) := by
      by_cases h1 : j = v / 8 <;> by_cases h2 : z / 8 = v % 8 <;> simp [h1, h2] <;> omega
    rw [Bool.and_comm ((V a.id).getLsbD z), hm, he, Bool.and_comm (decide _)]
  by_cases h16 : j = 16
  · subst h16
    simp only [↓reduceIte]
    refine (SemBWP.of_semWP (wp_andW (by omega : last.id < n8) (by omega : top.id < n8))).step ?_
    intro t n9 _ _ ⟨hn9, ht, _, htv⟩
    refine (SemBWP.of_semWP (wp_xorW (by omega) ht)).weaken ?_
    intro out n10 _ _ ⟨hn10, hout, _, houtv⟩
    refine ⟨by omega, hout, fun z hz => ?_⟩
    rw [houtv, BitVec.getLsbD_xor, hwbits z hz, htv, BitVec.getLsbD_and, hlastv, htopv, maskOf_bit _ _ hz,
      topWord_bit z hz]
    simp [laneBits, Bool.and_assoc]
  · simp only [h16, ↓reduceIte]
    refine SemBWP.pure fun _ _ _ => ⟨by omega, hw, fun z hz => ?_⟩
    rw [hwbits z hz]
    simp [laneBits, h16]

/-- `maskLaneW` on lanes `j, j + 1, ..`. -/
def maskAllW (b pm pd last top : W .u64) : List (W .u64) → Nat → SemM (List (W .u64))
  | [], _ => pure []
  | a :: as, j => do
    let w ← maskLaneW b pm pd last top a j
    let ws ← maskAllW b pm pd last top as (j + 1)
    pure (w :: ws)

theorem bwp_maskAllW {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool}
    {b pm pd last top : W .u64} {v : Nat} {isLast : Bool} (hv : v ≤ 136)
    (hbv : V b.id = BitVec.ofNat 64 (v / 8))
    (hpmv : ∀ z < 64, (V pm.id).getLsbD z = decide (z < 8 * (v % 8)))
    (hpdv : ∀ z < 64, (V pd.id).getLsbD z = (decide (z / 8 = v % 8) && (0x2A : UInt8).toNat.testBit (z % 8)))
    (hlastv : V last.id = maskOf isLast) (htopv : V top.id = topWord) :
    ∀ (as : List (W .u64)) (j n : Nat) (es : ESt), j + as.length ≤ 17 →
      b.id < n → pm.id < n → pd.id < n → last.id < n → top.id < n → (∀ w ∈ as, w.id < n) →
      SemBWP mem sponge CallOk V g gVal n es (maskAllW b pm pd last top as j) (fun out n' _ =>
        n ≤ n' ∧ out.length = as.length ∧ (∀ w ∈ out, w.id < n') ∧
        ∀ u < as.length, ∀ z < 64,
          (V (out.getD u ⟨0⟩).id).getLsbD z = laneBits v isLast (V (as.getD u ⟨0⟩).id) (j + u) z)
  | [], j, n, es, _, _, _, _, _, _, _ => SemBWP.pure fun _ _ _ => ⟨Nat.le_refl _, rfl, by simp, fun u hu => absurd hu (by simp)⟩
  | a :: as, j, n, es, hj, hb, hpm, hpd, hlast, htop, hids => by
    simp only [maskAllW]
    simp only [List.length_cons] at hj
    refine (bwp_maskLaneW (j := j) (by omega) hv hb hpm hpd hlast htop (hids a (by simp)) hbv hpmv hpdv hlastv
      htopv).step ?_
    intro w n1 es1 _ ⟨hn1, hw, hwv⟩
    refine (bwp_maskAllW hv hbv hpmv hpdv hlastv htopv as (j + 1) n1 es1 (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (fun w hw => by have := hids w (List.mem_cons_of_mem _ hw); omega)).step ?_
    intro ws n2 es2 _ ⟨hn2, hlen, hws, hwsv⟩
    refine SemBWP.pure fun _ _ _ => ⟨by omega, by simp [hlen], ?_, ?_⟩
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · omega
      · exact hws x hx
    · intro u hu z hz
      match u with
      | 0 => simpa using hwv z hz
      | u + 1 =>
        simp only [List.getD_cons_succ]
        rw [hwsv u (by simp at hu; omega) z hz, show j + 1 + u = j + (u + 1) by omega]

/-- Word-wise xor of two lists. -/
def xorStW : List (W .u64) → List (W .u64) → SemM (List (W .u64))
  | s :: ss, w :: ws => do
    let x ← xorW s w
    let xs ← xorStW ss ws
    pure (x :: xs)
  | _, _ => pure []

theorem bwp_xorStW {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} :
    ∀ (ss ws : List (W .u64)) (n : Nat) (es : ESt), (∀ w ∈ ss, w.id < n) → (∀ w ∈ ws, w.id < n) →
      ss.length = ws.length →
      SemBWP mem sponge CallOk V g gVal n es (xorStW ss ws) (fun out n' _ =>
        n ≤ n' ∧ out.length = ss.length ∧ (∀ w ∈ out, w.id < n') ∧
        ∀ u < ss.length, V (out.getD u ⟨0⟩).id = V (ss.getD u ⟨0⟩).id ^^^ V (ws.getD u ⟨0⟩).id)
  | [], _, n, es, _, _, _ => SemBWP.pure fun _ _ _ => ⟨Nat.le_refl _, rfl, by simp, fun u hu => absurd hu (by simp)⟩
  | _ :: _, [], n, es, _, _, h => absurd h (by simp)
  | s :: ss, w :: ws, n, es, h1, h2, hl => by
    simp only [xorStW]
    refine (SemBWP.of_semWP (wp_xorW (h1 s (by simp)) (h2 w (by simp)))).step ?_
    intro x n1 es1 _ ⟨hn1, hx, _, hxv⟩
    refine (bwp_xorStW ss ws n1 es1 (fun a ha => by have := h1 a (List.mem_cons_of_mem _ ha); omega)
      (fun a ha => by have := h2 a (List.mem_cons_of_mem _ ha); omega) (by simpa using hl)).step ?_
    intro xs n2 es2 _ ⟨hn2, hlen, hxs, hxsv⟩
    refine SemBWP.pure fun _ _ _ => ⟨by omega, by simp [hlen], ?_, ?_⟩
    · intro a ha
      simp only [List.mem_cons] at ha
      rcases ha with rfl | ha
      · omega
      · exact hxs a ha
    · intro u hu
      match u with
      | 0 => simpa using hxv
      | u + 1 => simpa using hxsv u (by simp at hu; omega)

private theorem agreeAt {V : Nat → BitVec 64} {es es' : ESt} {i : Nat}
    (hext : es.Extends es') (hAg : Agree V es') (hi : i < es.vals.length) : es.v i = V i :=
  ((Agree.of_extends hext hAg) i hi).symm

/-- The aligned `Keccak-p` permutation of a 25-word state (`SOp.hashAl`, performed in every lane). -/
def permW (st : List (W .u64)) : SemM (List (W .u64)) := fun _ => do
  let a ← CertSP.emitOp (.hashAl (st.map W.id) 25) rfl
  return (List.range 25).map fun i => ⟨a + i⟩

theorem bwp_permW {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {st : List (W .u64)} (hst : ∀ w ∈ st, w.id < n) :
    SemBWP mem sponge CallOk V g gVal n es (permW st) (fun out n' _ =>
      n ≤ n' ∧ out.length = 25 ∧ (∀ w ∈ out, w.id < n') ∧
      ∃ r : Reply, sponge (st.map (fun w => V w.id) ++ r) ∧
        ∀ k < 25, V (out.getD k ⟨0⟩).id = r.getD k 0#64) := ⟨by
  intro hlen hg hgVal hAg hSt hLog
  dsimp only [runSem, permW] at hAg hSt hLog ⊢
  let op : SOp := .hashAl (st.map W.id) 25
  have hnf : op.noField = true := rfl
  change Agree V (estep es op) at hAg
  change (estep es op).status = 0#64 at hSt
  change ∀ qr ∈ (estep es op).log, EnvLogOk mem sponge CallOk qr at hLog
  have hext : es.Extends (estep es op) := (estep_vals_len_and_extends es op hnf).2
  have hins : (st.map W.id).map es.v = st.map (fun w => V w.id) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro w hw
    exact agreeAt hext hAg (hlen ▸ hst w hw)
  have hes' : estep es op = (es.ask (.hash (st.map fun w => V w.id) 25)).pushAll
      ((List.range 25).map fun i => es.reply.getD i 0#64) := by
    simp only [op, estep, hashAlOp, hins]
  have hmem : (Query.hash (st.map fun w => V w.id) 25, es.reply) ∈ (estep es op).log := by
    rw [hes']; simp [ESt.pushAll, ESt.ask]
  have hsp : sponge (st.map (fun w => V w.id) ++ es.reply) := (hLog _ hmem).1.2
  have hval : ∀ k < 25, V (n + k) = es.reply.getD k 0#64 := by
    intro k hk
    rw [hAg (n + k) (by rw [hes']; simp [ESt.pushAll, ESt.ask]; omega), hes']
    simp only [ESt.pushAll, ESt.ask, ESt.v, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega)]
    have hsub : n + k - es.vals.length = k := by omega
    rw [hsub]
    simp [hk]
  show n ≤ n + 25 ∧ ((List.range 25).map fun i => (⟨n + i⟩ : W .u64)).length = 25 ∧
    (∀ w ∈ (List.range 25).map fun i => (⟨n + i⟩ : W .u64), w.id < n + 25) ∧
    ∃ r : Reply, sponge (st.map (fun w => V w.id) ++ r) ∧
      ∀ k < 25, V (((List.range 25).map fun i => (⟨n + i⟩ : W .u64)).getD k ⟨0⟩).id = r.getD k 0#64
  refine ⟨by omega, by simp, fun w hw => ?_, es.reply, hsp, fun k hk => ?_⟩
  · simp only [List.mem_map, List.mem_range] at hw
    obtain ⟨i, hi, rfl⟩ := hw
    show n + i < n + 25; omega
  · rw [getD_range_map n 25 k hk]
    exact hval k hk⟩

/-! ## 7. The message of a block lane -/

theorem getD_app_l {α : Type} (l l' : List α) (d : α) (n : Nat) (h : n < l.length) :
    (l ++ l').getD n d = l.getD n d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_app_r {α : Type} (l l' : List α) (d : α) (n : Nat) (h : l.length ≤ n) :
    (l ++ l').getD n d = l'.getD (n - l.length) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

/-- The message a block lane reads: the `r` bytes of the stream at cell `c` from byte `o`, and
with the salt flag the 32 bytes at cell `sp` in place of the first 32. -/
def msgOf (mem : Heap) (c : BitVec 64) (o r : Nat) (first : Bool) (sp : BitVec 64) : List UInt8 :=
  toU8 (if first then streamBytes mem sp 0 32 ++ (streamBytes mem c o r).drop 32 else streamBytes mem c o r)

theorem streamBytes_length (mem : Heap) (c : BitVec 64) (o r : Nat) : (streamBytes mem c o r).length = r := by
  simp [streamBytes]

theorem streamBytes_drop (mem : Heap) (c : BitVec 64) (o r k : Nat) (hk : k ≤ r) :
    (streamBytes mem c o r).drop k = streamBytes mem c (o + k) (r - k) := by
  have h := streamBytes_add mem c o k (r - k)
  rw [show k + (r - k) = r by omega] at h
  rw [h, List.drop_left' (streamBytes_length mem c o k)]

theorem msgOf_length (mem : Heap) (c : BitVec 64) (o r : Nat) (first : Bool) (sp : BitVec 64)
    (h : first = true → 32 ≤ r) : (msgOf mem c o r first sp).length = r := by
  unfold msgOf toU8
  cases first
  · simp [streamBytes_length]
  · simp [streamBytes_length]; have := h rfl; omega

theorem msgOf_drop (mem : Heap) (c : BitVec 64) (o r : Nat) (first : Bool) (sp : BitVec 64) (hr : 136 ≤ r) :
    (msgOf mem c o r first sp).drop 136 = toU8 (streamBytes mem c (o + 136) (r - 136)) := by
  unfold msgOf toU8
  rw [← List.map_drop]
  apply congrArg (List.map UInt8.ofNat)
  cases first
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact streamBytes_drop mem c o r 136 hr
  · simp only [↓reduceIte]
    rw [List.drop_append, List.drop_eq_nil_of_le (by simp [streamBytes_length]), List.nil_append,
      streamBytes_length, List.drop_drop, streamBytes_drop mem c o r _ (by omega)]

theorem byte_testBit (x k : Nat) (hx : x < 256) : (UInt8.ofNat x).toNat.testBit k = x.testBit k := by
  rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hx]

/-- Bit `k` of byte `t` of the message. -/
theorem msgOf_bit (mem : Heap) (c : BitVec 64) (o r : Nat) (first : Bool) (sp : BitVec 64)
    (h : first = true → 32 ≤ r) (t k : Nat) (ht : t < r) (hk : k < 8) :
    ((msgOf mem c o r first sp).getD t 0).toNat.testBit k =
      if first = true ∧ t < 32 then sbit mem sp (8 * t + k) else sbit mem c (8 * (o + t) + k) := by
  unfold msgOf toU8
  have hgd : ∀ (l : Bytes), t < l.length → (l.map UInt8.ofNat).getD t 0 = UInt8.ofNat (l.getD t 0) := by
    intro l hl
    simp [List.getD_eq_getElem?_getD, hl]
  cases first
  · simp only [Bool.false_eq_true, ↓reduceIte, false_and]
    rw [hgd _ (by rw [streamBytes_length]; exact ht)]
    have hb : (streamBytes mem c o r).getD t 0 = streamByte mem c (o + t) := by
      simp [streamBytes, List.getD_eq_getElem?_getD, ht]
    rw [hb, byte_testBit _ _ (by unfold streamByte; exact byteOf_lt _ _), streamByte_bit _ _ _ _ hk]
  · have h32 := h rfl
    simp only [↓reduceIte, true_and]
    have hlen : (streamBytes mem sp 0 32 ++ (streamBytes mem c o r).drop 32).length = r := by
      simp [streamBytes_length]; omega
    rw [hgd _ (by rw [hlen]; exact ht)]
    by_cases ht32 : t < 32
    · rw [getD_app_l _ _ _ _ (by rw [streamBytes_length]; exact ht32)]
      have hb : (streamBytes mem sp 0 32).getD t 0 = streamByte mem sp t := by
        simp [streamBytes, List.getD_eq_getElem?_getD, ht32]
      rw [hb, byte_testBit _ _ (by unfold streamByte; exact byteOf_lt _ _), streamByte_bit _ _ _ _ hk]
      simp [ht32]
    · rw [getD_app_r _ _ _ _ (by rw [streamBytes_length]; omega), streamBytes_length,
        streamBytes_drop mem c o r 32 h32]
      have hb : (streamBytes mem c (o + 32) (r - 32)).getD (t - 32) 0 = streamByte mem c (o + t) := by
        simp [streamBytes, List.getD_eq_getElem?_getD, show t - 32 < r - 32 by omega]
        congr 1; omega
      rw [hb, byte_testBit _ _ (by unfold streamByte; exact byteOf_lt _ _), streamByte_bit _ _ _ _ hk]
      simp [ht32]

/-- A message word: when its bytes are in the message, its bits are theirs. -/
def LaneOk (R : List UInt8) (j : Nat) (A : BitVec 64) : Prop :=
  ∀ z < 64, 8 * j + z / 8 < R.length → A.getLsbD z = (R.getD (8 * j + z / 8) 0).toNat.testBit (z % 8)

/-- **The lane's masked, padded word is the block's rate word.** -/
theorem laneBits_eq (R : List UInt8) (j : Nat) (hj : j < 17) (A : BitVec 64) (hA : LaneOk R j A) :
    ∀ z < 64, laneBits (min R.length 136) (decide (R.length < 136)) A j z = (blockWord R j).toBitVec.getLsbD z := by
  intro z hz
  rw [blockWord_bit R j z hj hz]
  unfold laneBits
  have e1 : (decide (8 * j + z / 8 < min R.length 136) && A.getLsbD z) =
      (decide (8 * j + z / 8 < min R.length 136) && (R.getD (8 * j + z / 8) 0).toNat.testBit (z % 8)) := by
    by_cases h : 8 * j + z / 8 < min R.length 136
    · simp only [h, decide_true, Bool.true_and]; exact hA z hz (by omega)
    · simp [h]
  have e2 : decide (min R.length 136 / 8 = j ∧ z / 8 = min R.length 136 % 8) =
      decide (R.length < 136 ∧ R.length / 8 = j ∧ z / 8 = R.length % 8) := by
    by_cases h : R.length < 136
    · simp [h, show min R.length 136 = R.length by omega]
    · simp only [h, false_and, decide_false]
      simp only [decide_eq_false_iff_not]; omega
  rw [e1, e2]
  by_cases h1 : j = 16 <;> by_cases h2 : R.length < 136 <;> by_cases h3 : z / 8 = 7 <;> simp [h1, h2, h3]

/-- The lanes the permutation takes: the state, with the block's rate words xored in. -/
theorem blockIn_lanes (stV : List (BitVec 64)) (R : List UInt8) (blkV : Nat → BitVec 64)
    (hblk : ∀ j < 17, blkV j = (blockWord R j).toBitVec) (j : Nat) (hj : j < 25) :
    (if j < 17 then stV.getD j 0 ^^^ blkV j else stV.getD j 0) = lanesOf (blockIn (ksOf stV) R) j := by
  unfold lanesOf
  rw [blockIn_lane _ _ j hj, UInt64.toBitVec_xor]
  have hk : (getLaneKs (ksOf stV) j).toBitVec = stV.getD j 0 := lanesOf_ksOf stV j hj
  rw [hk]
  by_cases h : j < 17
  · simp [h, hblk j h]
  · simp [h, blockWord_high R j (by omega)]

/-- **A 25-word query of the real sponge is `Dsig.Emit.keccakP12`.** -/
theorem perm_reply (sponge : SpongeRel)
    (hsp : ∀ io, sponge io → PanZk.Zkvm.SemVmLinks.SpongeReal 12 0x1F io ∨ PanZk.Zkvm.SemVmLinks.PermReal 12 io)
    (ins rep : List (BitVec 64)) (s : KeccakState) (hlen : ins.length = 25)
    (hins : ∀ j < 25, ins.getD j 0#64 = lanesOf s j) (h : sponge (ins ++ rep)) :
    ∀ i < 25, rep.getD i 0#64 = lanesOf (keccakP12 s) i := by
  rcases hsp _ h with hs | ⟨_, hp⟩
  · have := hs.1; simp [hlen] at this; omega
  · intro i hi
    have := hp i hi
    rw [getD_app_r _ _ _ _ (by omega), hlen, Nat.add_sub_cancel_left] at this
    rw [this]
    apply perm_lane
    intro j hj
    simp only [hj, ↓reduceIte]
    rw [getD_app_l _ _ _ _ (by omega)]
    exact hins j hj
    exact hi

end PanZk.WitnessedCall.Text
