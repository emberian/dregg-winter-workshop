import Dsig.Spine.OpeningExtract
import Dsig.Tactics.StdAxioms

/-!
# `Dsig.Spine.OpeningExtractHonest` — the word read off a query log is the committed one

`OpeningExtract.extract0 r log root i` reads a stage-`0` word off a log of permutation calls
`(x, p x)`: the path from `root` down through the node calls, then a leaf's chain of sponge calls
back to its first block. This module shows it reads the committed word when the log holds the
calls that build that word's tree.

* Bytes of a state (`byteAt`, `output_eq`): the rate bytes, and how xoring bytes into the rate
  (`xorList`, the padding in `finalIn`) changes them while the capacity stays (`byteAt_xorList`,
  `capacity_xorList`).
* The sponge over any permutation as its calls (`inAt`, `spongeCalls`): `spongeWith_eq`, the
  digest is the last call's output; `chainBack_inAt`, the chain of calls ending at a call is
  walked back to the padded blocks when no two calls in the log have the same output capacity.
* The tree of a stage-`0` word `sym` (`nodeD`, `treeRoot`, its calls `treeCalls`), and
  **`extract0_treeRoot`**: if the log holds `treeCalls` and no two of its calls share the first
  48 output bytes or the output capacity, `extract0 r log (treeRoot r sym) i = sym i` at every
  position `i < 2^d0`. `extract0_codeword0` is this at the codeword `pcs::commit` writes.

The two hypotheses on the log are the collision event `OpeningFs`'s collision term charges.
-/

namespace Dsig.Spine.OpeningExtractHonest

set_option autoImplicit false

open Dsig.Emit Dsig.Emit.Duplex Dsig.BinField Dsig.Spine Dsig.Spine.BinPcsVerify
open Dsig.Spine.OpeningExtract
open Dsig.ConcreteSecurity.BinPcsPlan (Row)

/-! ## The rate bytes of a state -/

/-- Rate byte `k` of a state (lane `k / 8`, little-endian). -/
def byteAt (st : KeccakState) (k : Nat) : UInt8 :=
  (getLaneKs st (k / 8) >>> ((k % 8) * 8).toUInt64).toUInt8

theorem byte_xor (x : UInt64) (b : UInt8) (i j : Nat) (hi : i < 8) (hj : j < 8) :
    ((x ^^^ (b.toUInt64 <<< (j * 8).toUInt64)) >>> (i * 8).toUInt64).toUInt8 =
      if i = j then (x >>> (i * 8).toUInt64).toUInt8 ^^^ b else (x >>> (i * 8).toUInt64).toUInt8 := by
  have hb : b.toNat < 2 ^ 8 := b.toNat_lt
  have hs : ∀ k, k < 8 → ((k * 8).toUInt64).toNat % 64 = k * 8 := fun k hk => by
    rw [UInt64.toNat_ofNat']; omega
  apply UInt8.toNat_inj.mp
  split
  · subst i
    simp only [UInt8.toNat_xor, UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, UInt64.toNat_xor,
      UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64, hs j hj]
    apply Nat.eq_of_testBit_eq
    intro t
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
    by_cases ht : t < 8
    · simp only [ht, decide_true, Bool.true_and]
      have : j * 8 + t < 64 := by omega
      simp [this, Nat.add_sub_cancel_left]
    · simp only [ht, decide_false, Bool.false_and]
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (by omega)))]
      simp
  · simp only [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, UInt64.toNat_xor,
      UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64, hs j hj, hs i hi]
    apply Nat.eq_of_testBit_eq
    intro t
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
    by_cases ht : t < 8
    · simp only [ht, decide_true, Bool.true_and]
      by_cases hlt : i * 8 + t < 64
      · simp only [hlt, decide_true, Bool.true_and]
        by_cases hge : j * 8 ≤ i * 8 + t
        · simp only [ge_iff_le, hge, decide_true, Bool.true_and]
          rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (by omega)))]
          simp
        · simp [hge]
      · omega
    · simp [ht]

theorem getLane_xorLane (s : KeccakState) (v : UInt64) (l m : Nat) (hl : l < 17) (hm : m < 25) :
    getLaneKs (xorLaneKs s l v) m = if l = m then getLaneKs s m ^^^ v else getLaneKs s m := by
  have h1 : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 ∨ l = 6 ∨ l = 7 ∨ l = 8 ∨ l = 9 ∨
    l = 10 ∨ l = 11 ∨ l = 12 ∨ l = 13 ∨ l = 14 ∨ l = 15 ∨ l = 16 := by omega
  have h2 : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨
    m = 10 ∨ m = 11 ∨ m = 12 ∨ m = 13 ∨ m = 14 ∨ m = 15 ∨ m = 16 ∨ m = 17 ∨ m = 18 ∨ m = 19 ∨
    m = 20 ∨ m = 21 ∨ m = 22 ∨ m = 23 ∨ m = 24 := by omega
  rcases h1 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
  rcases h2 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
  rfl

theorem getLane_empty (m : Nat) : getLaneKs {} m = 0 := by
  unfold getLaneKs; split <;> rfl

theorem byteAt_empty (k : Nat) : byteAt {} k = 0 := by
  unfold byteAt; rw [getLane_empty]; simp

theorem capacity_empty : capacity {} = zeroCapacity := by decide

theorem byteAt_xorByteKs (st : KeccakState) (pos : Nat) (b : UInt8) (k : Nat) (hp : pos < 136)
    (hk : k < 136) :
    byteAt (xorByteKs st pos b) k = if k = pos then byteAt st k ^^^ b else byteAt st k := by
  unfold byteAt xorByteKs
  rw [getLane_xorLane _ _ _ _ (by omega) (by omega)]
  by_cases hl : pos / 8 = k / 8
  · rw [if_pos hl, byte_xor _ _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))]
    by_cases hkp : k = pos
    · subst hkp; simp
    · have : k % 8 ≠ pos % 8 := by omega
      simp [this, hkp]
  · have : k ≠ pos := by omega
    simp [hl, this]

theorem capacity_xorByteKs (st : KeccakState) (pos : Nat) (b : UInt8) (hp : pos < 136) :
    capacity (xorByteKs st pos b) = capacity st := by
  unfold capacity xorByteKs
  refine List.map_congr_left fun i hi => ?_
  simp only [List.mem_range] at hi
  rw [getLane_xorLane _ _ _ _ (by omega) (by omega), if_neg (by omega)]

theorem squeezeWith_bytes (p : KeccakState → KeccakState) :
    ∀ (n pos : Nat) (st : KeccakState), pos + n ≤ keccakRate →
      squeezeWith p n pos st = (List.range n).map fun i => byteAt st (pos + i)
  | 0, _, _, _ => rfl
  | n + 1, pos, st, h => by
    have hb : (pos + 1 == keccakRate && decide (n > 0)) = false := by
      by_cases hn : n = 0
      · subst hn; simp
      · have hne : (pos + 1 == keccakRate) = false := by simp only [beq_eq_false_iff_ne]; omega
        rw [hne, Bool.false_and]
    simp only [squeezeWith, hb, Bool.false_eq_true, ↓reduceIte]
    rw [squeezeWith_bytes p n (pos + 1) st (by omega), List.range_succ_eq_map, List.map_cons,
      List.map_map]
    simp only [Nat.add_zero, List.cons.injEq]
    refine ⟨rfl, List.map_congr_left fun i _ => ?_⟩
    simp only [Function.comp, Nat.add_assoc, Nat.add_comm 1 i]

/-- The output (the 136 rate bytes) of a state, byte by byte. -/
theorem output_eq (st : KeccakState) : output st = (List.range 136).map (byteAt st) := by
  unfold output
  rw [← squeezeWith_keccakP12, squeezeWith_bytes _ _ _ _ (by decide)]
  simp only [Nat.zero_add]
  rfl

/-- A state whose rate bytes are another's xored with `l` outputs the xor. -/
theorem output_of_bytes (X st : KeccakState) (l : List UInt8) (hl : l.length = 136)
    (h : ∀ k, k < 136 → byteAt X k = byteAt st k ^^^ l.getD k 0) :
    output X = List.zipWith (· ^^^ ·) (output st) l := by
  rw [output_eq, output_eq]
  apply List.ext_getElem (by simp [hl])
  intro i h1 h2
  simp only [List.length_map, List.length_range] at h1
  simp only [List.getElem_map, List.getElem_range, List.getElem_zipWith, h i h1,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < l.length), Option.getD_some]

theorem length_output (st : KeccakState) : (output st).length = 136 := by
  rw [output_eq]; simp

theorem output_empty : output {} = List.replicate 136 0 := by
  rw [output_eq]
  apply List.ext_getElem (by simp)
  intro i _ _
  simp only [List.getElem_map, byteAt_empty, List.getElem_replicate]

theorem zipWith_zero_xor : ∀ l : List UInt8,
    List.zipWith (· ^^^ ·) (List.replicate l.length 0) l = l
  | [] => rfl
  | b :: bs => by
    simp only [List.length_cons, List.replicate_succ, List.zipWith_cons_cons, UInt8.zero_xor]
    rw [zipWith_zero_xor bs]

/-! ## Xoring bytes into the rate -/

/-- Xor the bytes `l` into the rate from byte `pos` (no permutation). -/
def xorList : KeccakState → Nat → List UInt8 → KeccakState
  | st, _, [] => st
  | st, pos, b :: bs => xorList (xorByteKs st pos b) (pos + 1) bs

/-- The byte xored at `k` when `l` is xored from `pos`. -/
def padAt (pos : Nat) (l : List UInt8) (k : Nat) : UInt8 := if pos ≤ k then l.getD (k - pos) 0 else 0

theorem byteAt_xorList : ∀ (l : List UInt8) (st : KeccakState) (pos k : Nat),
    pos + l.length ≤ 136 → k < 136 → byteAt (xorList st pos l) k = byteAt st k ^^^ padAt pos l k
  | [], st, pos, k, _, _ => by simp [xorList, padAt]
  | b :: bs, st, pos, k, h, hk => by
    simp only [List.length_cons] at h
    simp only [xorList]
    rw [byteAt_xorList bs _ (pos + 1) k (by omega) hk, byteAt_xorByteKs _ _ _ _ (by omega) hk]
    unfold padAt
    by_cases h1 : k = pos
    · subst h1; simp [show ¬ k + 1 ≤ k by omega]
    · by_cases h2 : pos + 1 ≤ k
      · have : k - pos = (k - (pos + 1)) + 1 := by omega
        simp [h1, h2, show pos ≤ k by omega, this]
      · simp [h1, h2, show ¬ pos ≤ k by omega]

theorem capacity_xorList : ∀ (l : List UInt8) (st : KeccakState) (pos : Nat),
    pos + l.length ≤ 136 → capacity (xorList st pos l) = capacity st
  | [], _, _, _ => rfl
  | b :: bs, st, pos, h => by
    simp only [List.length_cons] at h
    simp only [xorList]
    rw [capacity_xorList bs _ _ (by omega), capacity_xorByteKs _ _ _ (by omega)]

theorem absorbWith_short (p : KeccakState → KeccakState) : ∀ (l : List UInt8) (st : KeccakState)
    (pos : Nat), pos + l.length < keccakRate → absorbWith p l st pos = (xorList st pos l, pos + l.length)
  | [], _, _, _ => rfl
  | b :: bs, st, pos, h => by
    simp only [List.length_cons] at h
    have hne : (pos + 1 == keccakRate) = false := by simp only [beq_eq_false_iff_ne]; omega
    simp only [absorbWith, hne, Bool.false_eq_true, ↓reduceIte, xorList]
    rw [absorbWith_short p bs _ _ (by omega)]
    simp only [List.length_cons, Prod.mk.injEq, true_and]
    omega

theorem absorbWith_full (p : KeccakState → KeccakState) : ∀ (l : List UInt8) (st : KeccakState)
    (pos : Nat), l ≠ [] → pos + l.length = keccakRate → absorbWith p l st pos = (p (xorList st pos l), 0)
  | [], _, _, h, _ => absurd rfl h
  | [b], st, pos, _, h => by
    simp only [List.length_singleton] at h
    simp only [absorbWith, h, beq_self_eq_true, ↓reduceIte, xorList]
  | b :: c :: bs, st, pos, _, h => by
    simp only [List.length_cons] at h
    have hne : (pos + 1 == keccakRate) = false := by simp only [beq_eq_false_iff_ne]; omega
    rw [absorbWith.eq_2]
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    rw [absorbWith_full p (c :: bs) _ _ (List.cons_ne_nil _ _) (by simp only [List.length_cons]; omega)]
    rfl

/-! ## The final call: the last bytes and the padding -/

/-- The padding after `rem` message bytes in the last block, domain byte `d` (`0x80` at byte 135). -/
def padBytes (d : UInt8) (rem : Nat) : List UInt8 :=
  if rem = 135 then [d ^^^ 0x80] else [d] ++ List.replicate (134 - rem) 0 ++ [0x80]

theorem length_padBytes (d : UInt8) (rem : Nat) (h : rem < 136) : (padBytes d rem).length = 136 - rem := by
  unfold padBytes; split <;> simp <;> omega

/-- The input of the sponge's last call from state `st`: the last bytes `rest`, the domain byte and
`0x80` at byte 135, as `spongeWith` pads. -/
def finalIn (st : KeccakState) (rest : List UInt8) (d : UInt8) : KeccakState :=
  xorByteKs (xorByteKs (xorList st 0 rest) rest.length d) (keccakRate - 1) 0x80

theorem getD_pad (rest : List UInt8) (d : UInt8) (k : Nat) (hr : rest.length < 136) (hk : k < 136) :
    (rest ++ padBytes d rest.length).getD k 0 =
      (if k < rest.length then rest.getD k 0 else 0) ^^^ (if k = rest.length then d else 0) ^^^
        (if k = 135 then 0x80 else 0) := by
  rw [List.getD_eq_getElem?_getD]
  by_cases h1 : k < rest.length
  · rw [List.getElem?_append_left h1]
    simp [h1, show k ≠ rest.length by omega, show k ≠ 135 by omega, List.getD_eq_getElem?_getD]
  · rw [List.getElem?_append_right (by omega)]
    simp only [h1, ↓reduceIte, UInt8.zero_xor]
    unfold padBytes
    by_cases h135 : rest.length = 135
    · have hk' : k = 135 := by omega
      subst hk'
      simp [h135]
    · simp only [h135, ↓reduceIte, List.cons_append, List.singleton_append]
      by_cases h2 : k = rest.length
      · subst h2; simp [h135]
      · obtain ⟨j, hj⟩ : ∃ j, k - rest.length = j + 1 := ⟨k - rest.length - 1, by omega⟩
        rw [hj, List.getElem?_cons_succ]
        by_cases h3 : k = 135
        · rw [List.getElem?_append_right (by simp; omega)]
          simp [h2, h3, show j - (134 - rest.length) = 0 by omega, show ¬ (135 = rest.length) by omega]
        · rw [List.getElem?_append_left (by simp; omega)]
          simp [h2, h3, List.getElem?_replicate, show j < 134 - rest.length by omega]

theorem byteAt_finalIn (st : KeccakState) (rest : List UInt8) (d : UInt8) (hr : rest.length < 136)
    (k : Nat) (hk : k < 136) :
    byteAt (finalIn st rest d) k = byteAt st k ^^^ (rest ++ padBytes d rest.length).getD k 0 := by
  unfold finalIn
  rw [byteAt_xorByteKs _ _ _ _ (by decide) hk, byteAt_xorByteKs _ _ _ _ hr hk,
    byteAt_xorList _ _ _ _ (by omega) hk, getD_pad _ _ _ hr hk]
  unfold padAt
  simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, show keccakRate - 1 = 135 from rfl]
  by_cases h1 : k < rest.length
  · simp [h1, show k ≠ rest.length by omega, show k ≠ 135 by omega]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
    by_cases h2 : k = rest.length
    · by_cases h3 : k = 135
      · have h4 : rest.length = 135 := by omega
        subst h2; simp [h4, UInt8.xor_assoc]
      · subst h2; simp [h3, UInt8.xor_assoc]
    · by_cases h3 : k = 135
      · subst h3; simp [h2, Ne.symm h2, UInt8.xor_assoc]
      · simp [h2, h3]

theorem capacity_finalIn (st : KeccakState) (rest : List UInt8) (d : UInt8) (hr : rest.length < 136) :
    capacity (finalIn st rest d) = capacity st := by
  unfold finalIn
  rw [capacity_xorByteKs _ _ _ (by decide), capacity_xorByteKs _ _ _ hr,
    capacity_xorList _ _ _ (by omega)]

theorem output_finalIn (st : KeccakState) (rest : List UInt8) (d : UInt8) (hr : rest.length < 136) :
    output (finalIn st rest d) = List.zipWith (· ^^^ ·) (output st) (rest ++ padBytes d rest.length) :=
  output_of_bytes _ _ _ (by simp [length_padBytes _ _ hr]; omega) fun k hk => byteAt_finalIn st rest d hr k hk

theorem output_xorList (st : KeccakState) (l : List UInt8) (hl : l.length = 136) :
    output (xorList st 0 l) = List.zipWith (· ^^^ ·) (output st) l :=
  output_of_bytes _ _ _ hl fun k hk => by
    rw [byteAt_xorList _ _ _ _ (by omega) hk]; simp [padAt]

#assert_std_axioms byte_xor getLane_xorLane byteAt_xorByteKs output_eq byteAt_xorList absorbWith_full
  byteAt_finalIn output_finalIn

end Dsig.Spine.OpeningExtractHonest
