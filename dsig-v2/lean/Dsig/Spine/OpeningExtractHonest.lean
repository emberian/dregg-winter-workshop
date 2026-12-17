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
* The tree of a stage-`0` word `sym` at digest width `db` (`nodeD`, `treeRoot`, its calls
  `treeCalls`), and **`extract0_treeRoot`**: at every width `db ≤ 48`, if the log holds `treeCalls`
  and no two of its calls share the first `db` output bytes or the output capacity,
  `extract0 db r log (treeRoot db r sym) i = sym i` at every position `i < 2^d0`.
  `extract0_codeword0` is this at the codeword `pcs::commit` writes.

The two hypotheses on the log are the collision event `OpeningFs`'s collision term charges.
-/

namespace Dsig.Spine.OpeningExtractHonest

set_option autoImplicit false

open Dsig.Emit Dsig.Emit.Duplex Dsig.BinField Dsig.Spine Dsig.Spine.BinPcsVerify
open Dsig.Spine.OpeningExtract
open Dsig.Piop CommRingOps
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

/-! ## The sponge as its calls -/

/-- The state before block `j` of the sponge of `m` over `p`. -/
def stAt (p : KeccakState → KeccakState) (m : List UInt8) : Nat → KeccakState
  | 0 => {}
  | j + 1 => p (xorList (stAt p m j) 0 ((m.drop (136 * j)).take 136))

/-- Call `j`'s input: a full block before the last call, the last bytes and the padding in it. -/
def inAt (p : KeccakState → KeccakState) (m : List UInt8) (d : UInt8) (j : Nat) : KeccakState :=
  if j < m.length / 136 then xorList (stAt p m j) 0 ((m.drop (136 * j)).take 136)
  else finalIn (stAt p m j) (m.drop (136 * j)) d

/-- Block `j` as call `j` absorbs it. -/
def blockAt (m : List UInt8) (d : UInt8) (j : Nat) : List UInt8 :=
  if j < m.length / 136 then (m.drop (136 * j)).take 136
  else m.drop (136 * j) ++ padBytes d (m.length % 136)

/-- The sponge's permutation calls `(x, p x)`. -/
def spongeCalls (p : KeccakState → KeccakState) (m : List UInt8) (d : UInt8) :
    List (KeccakState × KeccakState) :=
  (List.range (m.length / 136 + 1)).map fun j => (inAt p m d j, p (inAt p m d j))

theorem length_drop_last (m : List UInt8) : (m.drop (136 * (m.length / 136))).length = m.length % 136 := by
  rw [List.length_drop]; have := Nat.div_add_mod m.length 136; omega

theorem length_take_block (m : List UInt8) (j : Nat) (h : j < m.length / 136) :
    ((m.drop (136 * j)).take 136).length = 136 := by
  have := Nat.div_mul_le_self m.length 136
  simp only [List.length_take, List.length_drop]; omega

theorem absorbWith_from (p : KeccakState → KeccakState) (m : List UInt8) : ∀ (n j : Nat),
    j + n = m.length / 136 →
    absorbWith p (m.drop (136 * j)) (stAt p m j) 0 =
      (xorList (stAt p m (m.length / 136)) 0 (m.drop (136 * (m.length / 136))),
        (m.drop (136 * (m.length / 136))).length)
  | 0, j, h => by
    rw [Nat.add_zero] at h
    subst h
    rw [absorbWith_short p (m.drop (136 * (m.length / 136))) (stAt p m (m.length / 136)) 0
      (by rw [Nat.zero_add, length_drop_last]; exact Nat.mod_lt _ (by decide))]
    simp
  | n + 1, j, h => by
    have hb := length_take_block m j (by omega)
    rw [← List.take_append_drop 136 (m.drop (136 * j)), absorbWith_append,
      absorbWith_full p ((m.drop (136 * j)).take 136) (stAt p m j) 0
        (fun e => by rw [e] at hb; simp at hb) (by rw [hb]; rfl), List.drop_drop]
    simp only
    rw [show 136 * j + 136 = 136 * (j + 1) by omega]
    exact absorbWith_from p m n (j + 1) (by omega)

/-- **The sponge's digest is its last call's output**, at every output length up to the rate. -/
theorem spongeWith_eq (p : KeccakState → KeccakState) (m : List UInt8) (d : UInt8) (n : Nat)
    (hn : n ≤ 136) :
    spongeWith p m d n = (output (p (inAt p m d (m.length / 136)))).take n := by
  have h := absorbWith_from p m (m.length / 136) 0 (by omega)
  simp only [Nat.mul_zero, List.drop_zero] at h
  unfold spongeWith
  rw [show (stAt p m 0) = {} from rfl] at h
  rw [h]
  simp only
  rw [squeezeWith_bytes _ _ _ _ (by rw [Nat.zero_add]; exact hn), output_eq, ← List.map_take,
    List.take_range, Nat.min_eq_left hn]
  unfold inAt
  simp only [Nat.lt_irrefl, ↓reduceIte, Nat.zero_add]
  rfl

theorem blockAt_lt (m : List UInt8) (d : UInt8) (j : Nat) (h : j < m.length / 136) :
    blockAt m d j = (m.drop (136 * j)).take 136 := by unfold blockAt; simp [h]

theorem length_blockAt (m : List UInt8) (d : UInt8) (j : Nat) (h : j ≤ m.length / 136) :
    (blockAt m d j).length = 136 := by
  unfold blockAt
  split
  · exact length_take_block m j (by assumption)
  · have hj : j = m.length / 136 := by omega
    subst hj
    rw [List.length_append, length_drop_last, length_padBytes _ _ (Nat.mod_lt _ (by decide))]
    have := Nat.mod_lt m.length (show 136 > 0 by decide); omega

theorem output_inAt (p : KeccakState → KeccakState) (m : List UInt8) (d : UInt8) (j : Nat)
    (h : j ≤ m.length / 136) :
    output (inAt p m d j) = List.zipWith (· ^^^ ·) (output (stAt p m j)) (blockAt m d j) ∧
      capacity (inAt p m d j) = capacity (stAt p m j) := by
  unfold inAt blockAt
  by_cases hj : j < m.length / 136
  · simp only [hj, ↓reduceIte]
    exact ⟨output_xorList _ _ (length_take_block m j hj),
      capacity_xorList _ _ _ (by rw [Nat.zero_add, length_take_block m j hj]; exact Nat.le_refl _)⟩
  · have hj' : j = m.length / 136 := by omega
    simp only [hj, ↓reduceIte]
    subst hj'
    have hr := length_drop_last m
    have hlt : (m.drop (136 * (m.length / 136))).length < 136 := by rw [hr]; exact Nat.mod_lt _ (by decide)
    refine ⟨?_, capacity_finalIn _ _ _ hlt⟩
    rw [output_finalIn _ _ _ hlt, hr]

theorem find?_of_unique {α : Type} (P : α → Bool) (e : α) : ∀ (log : List α), e ∈ log → P e = true →
    (∀ e' ∈ log, P e' = true → e' = e) → log.find? P = some e
  | [], he, _, _ => absurd he (List.not_mem_nil)
  | a :: l, he, hP, hu => by
    by_cases ha : P a = true
    · rw [List.find?_cons_of_pos ha, hu a List.mem_cons_self ha]
    · rw [List.find?_cons_of_neg ha]
      have hne : a ≠ e := fun h => ha (h ▸ hP)
      exact find?_of_unique P e l ((List.mem_cons.mp he).resolve_left (Ne.symm hne)) hP
        fun e' h' => hu e' (List.mem_cons_of_mem _ h')

theorem findSome?_of_unique {α β : Type} (f : α → Option β) (e : α) (v : β) : ∀ (log : List α),
    e ∈ log → f e = some v → (∀ e' ∈ log, (f e').isSome = true → e' = e) → log.findSome? f = some v
  | [], he, _, _ => absurd he (List.not_mem_nil)
  | a :: l, he, hf, hu => by
    cases ha : f a with
    | some w =>
      have hae : a = e := hu a List.mem_cons_self (by rw [ha]; rfl)
      simp only [List.findSome?_cons, ha]
      rw [hae, hf] at ha
      exact ha.symm
    | none =>
      simp only [List.findSome?_cons, ha]
      have hne : a ≠ e := fun h => by rw [h, hf] at ha; cases ha
      exact findSome?_of_unique f e v l ((List.mem_cons.mp he).resolve_left (Ne.symm hne)) hf
        fun e' h' => hu e' (List.mem_cons_of_mem _ h')

theorem xorBytes_zipWith : ∀ (a b : List UInt8), a.length = b.length →
    xorBytes (List.zipWith (· ^^^ ·) a b) a = b
  | [], [], _ => rfl
  | x :: a, y :: b, h => by
    simp only [List.zipWith_cons_cons, xorBytes] at h ⊢
    rw [show (x ^^^ y) ^^^ x = y by rw [UInt8.xor_comm x y, UInt8.xor_assoc, UInt8.xor_self, UInt8.xor_zero]]
    have := xorBytes_zipWith a b (by simpa using h)
    unfold xorBytes at this
    rw [this]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

/-- **The chain of calls walks back to the blocks**, when no two calls in the log have the same
output capacity. -/
theorem chainBack_inAt [H : Permutation] (log : Log) (m : List UInt8) (d : UInt8)
    (hin : ∀ c ∈ spongeCalls H.perm m d, c ∈ log)
    (hcap : ∀ e ∈ log, ∀ e' ∈ log, capacity e.2 = capacity e'.2 → e = e') :
    ∀ j, j ≤ m.length / 136 →
      chainBack log j (inAt H.perm m d j) = some ((List.range (j + 1)).map (blockAt m d))
  | 0, h => by
    obtain ⟨ho, hc⟩ := output_inAt H.perm m d 0 h
    unfold chainBack
    rw [hc]
    simp only [stAt, capacity_empty, beq_self_eq_true, ↓reduceIte, ho, output_empty]
    rw [← length_blockAt m d 0 h, zipWith_zero_xor]
    rfl
  | j + 1, h => by
    obtain ⟨ho, hc⟩ := output_inAt H.perm m d (j + 1) h
    have hst : stAt H.perm m (j + 1) = H.perm (inAt H.perm m d j) := by
      show H.perm _ = H.perm _
      unfold inAt; simp [show j < m.length / 136 by omega]
    have hmem : (inAt H.perm m d j, H.perm (inAt H.perm m d j)) ∈ log :=
      hin _ (List.mem_map.mpr ⟨j, List.mem_range.mpr (by omega), rfl⟩)
    have hfind : log.find? (fun e => capacity e.2 == capacity (inAt H.perm m d (j + 1))) =
        some (inAt H.perm m d j, H.perm (inAt H.perm m d j)) :=
      find?_of_unique _ _ log hmem (by rw [hc, hst]; simp)
        fun e' he' hp => hcap e' he' _ hmem (by rw [beq_iff_eq] at hp; rw [hp, hc, hst])
    unfold chainBack
    rw [hfind]
    simp only
    rw [chainBack_inAt log m d hin hcap j (by omega), Option.map_some, ho, hst,
      xorBytes_zipWith _ _ (by rw [length_output, length_blockAt m d _ h]), List.range_succ,
      List.map_append]
    simp [List.range_succ]

theorem flatten_take_blocks (m : List UInt8) (d : UInt8) : ∀ n, n ≤ m.length / 136 →
    ((List.range n).map (blockAt m d)).flatten = m.take (136 * n)
  | 0, _ => by simp
  | n + 1, h => by
    rw [List.range_succ, List.map_append, List.flatten_append, flatten_take_blocks m d n (by omega)]
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
    rw [blockAt_lt m d n (by omega), show 136 * (n + 1) = 136 * n + 136 by omega, List.take_add]

theorem flatten_blocks (m : List UInt8) (d : UInt8) :
    ((List.range (m.length / 136 + 1)).map (blockAt m d)).flatten = m ++ padBytes d (m.length % 136) := by
  rw [List.range_succ, List.map_append, List.flatten_append, flatten_take_blocks m d _ (Nat.le_refl _)]
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
  unfold blockAt
  simp only [Nat.lt_irrefl, ↓reduceIte]
  rw [← List.append_assoc, List.take_append_drop]

/-! ## Words, leaves and nodes -/

theorem length_le64 (n : Nat) : (le64 n).length = 8 := by simp [le64]

theorem leNat_le64 (n : Nat) : leNat (le64 n) = n % 2 ^ 64 := by
  simp only [le64, leNat, List.range, List.range.loop, List.map_cons, List.map_nil, List.foldr_cons,
    List.foldr_nil, Nat.shiftRight_eq_div_pow, Nat.toUInt8, UInt8.toNat_ofNat', Nat.reduceMul,
    Nat.reducePow, Nat.mod_mod]
  omega

theorem gfOf_gfBytes (v : GF2_64) : gfOf (gfBytes v) = v := by
  obtain ⟨val, hv⟩ := v
  unfold gfOf gfBytes GF2_64.ofNat
  simp only [leNat_le64, Nat.mod_mod, Nat.mod_eq_of_lt hv]

theorem chunks_go_gfBytes : ∀ (vals : List GF2_64) (fuel : Nat),
    (vals.flatMap gfBytes).length ≤ fuel → chunks.go 8 fuel (vals.flatMap gfBytes) = vals.map gfBytes
  | [], fuel, _ => by cases fuel <;> rfl
  | v :: vs, fuel, h => by
    have h8 : (gfBytes v).length = 8 := length_le64 _
    simp only [List.flatMap_cons, List.length_append, h8] at h ⊢
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    obtain ⟨b, bs, hb⟩ : ∃ b bs, gfBytes v ++ vs.flatMap gfBytes = b :: bs := by
      cases hc : gfBytes v ++ vs.flatMap gfBytes with
      | nil => have := congrArg List.length hc; simp [h8] at this
      | cons b bs => exact ⟨b, bs, rfl⟩
    rw [hb]
    simp only [chunks.go, List.map_cons]
    rw [← hb, List.take_left' h8, List.drop_left' h8, chunks_go_gfBytes vs f (by omega)]

theorem chunks_gfBytes (vals : List GF2_64) : chunks 8 (vals.flatMap gfBytes) = vals.map gfBytes :=
  chunks_go_gfBytes vals _ (Nat.le_refl _)

theorem length_flatMap_gfBytes : ∀ vals : List GF2_64, (vals.flatMap gfBytes).length = 8 * vals.length
  | [] => rfl
  | v :: vs => by
    simp only [List.flatMap_cons, List.length_append, length_flatMap_gfBytes vs, List.length_cons,
      gfBytes, length_le64]
    omega

theorem leafPad_eq (rem : Nat) : leafPad rem = padBytes 0x1A rem := by
  unfold leafPad padBytes; split <;> rfl

/-- A node call's input: the children, the address, the domain byte `0x1B` and `0x80`. -/
def nodeIn (tree lvl idx : Nat) (a b : Bytes) : KeccakState :=
  finalIn {} (a ++ b ++ le64 tree ++ le64 lvl ++ le64 idx) 0x1B

theorem length_nodeMsg (db tree lvl idx : Nat) (a b : Bytes) (ha : a.length = db) (hb : b.length = db) :
    (a ++ b ++ le64 tree ++ le64 lvl ++ le64 idx).length = 2 * db + 24 := by
  simp [ha, hb, length_le64]
  omega

theorem inAt_short (p : KeccakState → KeccakState) (m : List UInt8) (d : UInt8) (h : m.length < 136) :
    inAt p m d (m.length / 136) = finalIn {} m d := by
  unfold inAt
  rw [Nat.div_eq_of_lt h]
  simp [stAt]

/-- A node of two `db`-byte children, `db ≤ 48`, is one permutation call: its digest is the first
`db` output bytes. -/
theorem hashNode_eq [H : Permutation] (db tree lvl idx : Nat) (hdb : db ≤ 48) (a b : Bytes)
    (ha : a.length = db) (hb : b.length = db) :
    hashNode (.turboShake db) tree lvl idx a b = (output (H.perm (nodeIn tree lvl idx a b))).take db := by
  show H.sponge (a ++ b ++ le64 tree ++ le64 lvl ++ le64 idx) 0x1B db = _
  rw [H.sponge_eq, spongeWith_eq _ _ _ _ (by omega),
    inAt_short _ _ _ (by rw [length_nodeMsg _ _ _ _ _ _ ha hb]; omega)]
  rfl

theorem output_nodeIn (db tree lvl idx : Nat) (hdb : db ≤ 48) (a b : Bytes) (ha : a.length = db)
    (hb : b.length = db) :
    output (nodeIn tree lvl idx a b) = a ++ b ++ nodeTail db tree lvl idx := by
  have hl := length_nodeMsg db tree lvl idx a b ha hb
  unfold nodeIn
  rw [output_finalIn _ _ _ (by omega), output_empty, hl]
  have hpad : padBytes 0x1B (2 * db + 24) = [0x1B] ++ List.replicate (110 - 2 * db) 0 ++ [0x80] := by
    unfold padBytes
    rw [if_neg (by omega), show 134 - (2 * db + 24) = 110 - 2 * db by omega]
  have hfull : (a ++ b ++ le64 tree ++ le64 lvl ++ le64 idx ++ padBytes 0x1B (2 * db + 24)).length = 136 := by
    rw [List.length_append, hl, hpad]; simp; omega
  rw [← hfull, zipWith_zero_xor, hpad]
  simp [nodeTail, List.append_assoc]

theorem capacity_nodeIn (db tree lvl idx : Nat) (hdb : db ≤ 48) (a b : Bytes) (ha : a.length = db)
    (hb : b.length = db) :
    capacity (nodeIn tree lvl idx a b) = zeroCapacity := by
  unfold nodeIn
  rw [capacity_finalIn _ _ _ (by rw [length_nodeMsg _ _ _ _ _ _ ha hb]; omega), capacity_empty]

theorem shiftRight_succ_eq (q lvl : Nat) : q >>> lvl = 2 * (q >>> (lvl + 1)) + (q >>> lvl) % 2 := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
  omega

/-! ## The tree of a stage-`0` word -/

section Tree

variable [H : Permutation] (db : Nat) (r : Row) (sym : Nat → GF2_64)

/-- Stage-`0` fiber `q` of the word `sym`. -/
def fiber (q : Nat) : List GF2_64 := (List.range (fiberWidth r)).map fun j => sym (q * fiberWidth r + j)

/-- The message leaf `q` hashes: the fiber's words and the leaf address. -/
def leafMsg (q : Nat) : Bytes := (fiber r sym q).flatMap gfBytes ++ leafAddr 0 q

/-- The `db`-byte digest of the node at height `h` and index `idx` of the stage-`0` tree of `sym`. -/
def nodeD : Nat → Nat → Bytes
  | 0, q => hashLeafGf (.turboShake db) 0 q (fiber r sym q)
  | h + 1, idx => hashNode (.turboShake db) 0 (h + 1) idx (nodeD h (2 * idx)) (nodeD h (2 * idx + 1))

/-- The permutation calls that compute `nodeD h idx`: a leaf's sponge calls, a node's one call. -/
def nodeCalls : Nat → Nat → List (KeccakState × KeccakState)
  | 0, q => spongeCalls H.perm (leafMsg r sym q) 0x1A
  | h + 1, idx =>
    (nodeIn 0 (h + 1) idx (nodeD db r sym h (2 * idx)) (nodeD db r sym h (2 * idx + 1)),
      H.perm (nodeIn 0 (h + 1) idx (nodeD db r sym h (2 * idx)) (nodeD db r sym h (2 * idx + 1)))) ::
      (nodeCalls h (2 * idx) ++ nodeCalls h (2 * idx + 1))

/-- **The root of the stage-`0` tree of `sym`** (`tree_of_gf64_fibers` at stage `0`). -/
def treeRoot : Bytes := nodeD db r sym (d0 r - r.folds.headD 0) 0

/-- **The calls that build the stage-`0` tree of `sym`.** -/
def treeCalls : List (KeccakState × KeccakState) := nodeCalls db r sym (d0 r - r.folds.headD 0) 0

theorem length_nodeD (hdb : db ≤ 48) : ∀ h idx, (nodeD db r sym h idx).length = db
  | 0, q => by
    show (H.sponge _ 0x1A db).length = db
    rw [H.sponge_eq, spongeWith_eq _ _ _ _ (by omega), List.length_take, length_output]; omega
  | h + 1, idx => by
    show (hashNode _ _ _ _ _ _).length = db
    rw [hashNode_eq _ _ _ _ hdb _ _ (length_nodeD hdb h _) (length_nodeD hdb h _), List.length_take,
      length_output]
    omega

omit H in
theorem length_leafMsg (q : Nat) : (leafMsg r sym q).length = 8 * fiberWidth r + 8 := by
  rw [leafMsg, List.length_append, length_flatMap_gfBytes]
  simp [fiber, leafAddr, length_le64]

/-- **A leaf's payload is read back from the log.** -/
theorem leafPayload_eq (hdb : db ≤ 48) (log : Log) (q : Nat) (hin : ∀ c ∈ nodeCalls db r sym 0 q, c ∈ log)
    (hdig : ∀ e ∈ log, ∀ e' ∈ log, (output e.2).take db = (output e'.2).take db → e = e')
    (hcap : ∀ e ∈ log, ∀ e' ∈ log, capacity e.2 = capacity e'.2 → e = e') :
    leafPayload db r log q (nodeD db r sym 0 q) = some (fiber r sym q) := by
  have hlen : (leafMsg r sym q).length = 8 * fiberWidth r + 8 := length_leafMsg r sym q
  have hdigEq : nodeD db r sym 0 q =
      (output (H.perm (inAt H.perm (leafMsg r sym q) 0x1A ((leafMsg r sym q).length / 136)))).take db := by
    show H.sponge _ 0x1A db = _
    rw [H.sponge_eq, spongeWith_eq _ _ _ _ (by omega)]
    rfl
  have hmem : (inAt H.perm (leafMsg r sym q) 0x1A ((leafMsg r sym q).length / 136),
      H.perm (inAt H.perm (leafMsg r sym q) 0x1A ((leafMsg r sym q).length / 136))) ∈ log :=
    hin _ (List.mem_map.mpr ⟨_, List.mem_range.mpr (Nat.lt_succ_self _), rfl⟩)
  have hfind : log.find? (fun e => (output e.2).take db == nodeD db r sym 0 q) =
      some (inAt H.perm (leafMsg r sym q) 0x1A ((leafMsg r sym q).length / 136),
        H.perm (inAt H.perm (leafMsg r sym q) 0x1A ((leafMsg r sym q).length / 136))) :=
    find?_of_unique _ _ log hmem (by rw [hdigEq]; simp)
      fun e' he' hp => hdig e' he' _ hmem (by rw [beq_iff_eq] at hp; rw [hp, hdigEq])
  have hchain := chainBack_inAt log (leafMsg r sym q) 0x1A (fun c hc => hin c hc) hcap
    ((leafMsg r sym q).length / 136) (Nat.le_refl _)
  have hw : ((fiber r sym q).flatMap gfBytes).length = 8 * fiberWidth r := by
    rw [length_flatMap_gfBytes]; simp [fiber]
  have haddr : (leafMsg r sym q).drop (8 * fiberWidth r) = leafAddr 0 q := List.drop_left' hw
  have hwords : (leafMsg r sym q).take (8 * fiberWidth r) = (fiber r sym q).flatMap gfBytes :=
    List.take_left' hw
  have hdec : ((fiber r sym q).map gfBytes).map gfOf = fiber r sym q := by
    rw [List.map_map]
    conv => rhs; rw [← List.map_id (fiber r sym q)]
    exact List.map_congr_left fun v _ => gfOf_gfBytes v
  unfold leafPayload
  simp only [hfind]
  rw [show 8 * fiberWidth r + 8 = (leafMsg r sym q).length from hlen.symm]
  simp only [hchain]
  rw [flatten_blocks, List.drop_left, List.take_left, leafPad_eq, haddr,
    List.take_append_of_le_length (by rw [hlen]; omega), hwords]
  simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, chunks_gfBytes, hdec]

/-- **The descent from a node reaches the leaf**, when the log holds the subtree's calls and no
two of its calls share the first `db` output bytes. -/
theorem descend_nodeD (hdb : db ≤ 48) (log : Log)
    (hdig : ∀ e ∈ log, ∀ e' ∈ log, (output e.2).take db = (output e'.2).take db → e = e') :
    ∀ (lvl idx q : Nat), (∀ c ∈ nodeCalls db r sym lvl idx, c ∈ log) → q >>> lvl = idx →
      descend db log 0 q lvl idx (nodeD db r sym lvl idx) = some (nodeD db r sym 0 q)
  | 0, idx, q, _, h => by
    simp only [Nat.shiftRight_zero] at h
    subst h; rfl
  | lvl + 1, idx, q, hin, h => by
    have hl := length_nodeD db r sym hdb lvl (2 * idx)
    have hr := length_nodeD db r sym hdb lvl (2 * idx + 1)
    obtain ⟨x, hx⟩ : ∃ x, nodeIn 0 (lvl + 1) idx (nodeD db r sym lvl (2 * idx))
        (nodeD db r sym lvl (2 * idx + 1)) = x := ⟨_, rfl⟩
    have hox : output x = nodeD db r sym lvl (2 * idx) ++ nodeD db r sym lvl (2 * idx + 1) ++
        nodeTail db 0 (lvl + 1) idx := hx ▸ output_nodeIn _ _ _ _ hdb _ _ hl hr
    have hcx : capacity x = zeroCapacity := hx ▸ capacity_nodeIn _ _ _ _ hdb _ _ hl hr
    have hmem : (x, H.perm x) ∈ log := hx ▸ hin _ List.mem_cons_self
    have hdg : nodeD db r sym (lvl + 1) idx = (output (H.perm x)).take db :=
      hx ▸ hashNode_eq _ _ _ _ hdb _ _ hl hr
    have hfind : findNode db log (nodeD db r sym (lvl + 1) idx) 0 (lvl + 1) idx =
        some (nodeD db r sym lvl (2 * idx), nodeD db r sym lvl (2 * idx + 1)) := by
      unfold findNode
      refine findSome?_of_unique _ (x, H.perm x) _ log hmem ?_ fun e' he' hs => ?_
      · simp only
        rw [hox, hcx, ← hdg]
        have hab : (nodeD db r sym lvl (2 * idx) ++ nodeD db r sym lvl (2 * idx + 1)).length = 2 * db := by
          simp [hl, hr]; omega
        rw [List.drop_left' hab, List.append_assoc, List.take_left' hl, List.drop_left' hl,
          List.take_left' hr]
        simp
      · refine hdig e' he' _ hmem ?_
        rw [← hdg]
        revert hs
        obtain ⟨a, b⟩ := e'
        simp only
        split
        · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; intro; exact hc.1.1
        · simp
    have hinL : ∀ c ∈ nodeCalls db r sym lvl (2 * idx), c ∈ log := fun c hc =>
      hin c (List.mem_cons_of_mem _ (List.mem_append_left _ hc))
    have hinR : ∀ c ∈ nodeCalls db r sym lvl (2 * idx + 1), c ∈ log := fun c hc =>
      hin c (List.mem_cons_of_mem _ (List.mem_append_right _ hc))
    have hq := shiftRight_succ_eq q lvl
    rw [h] at hq
    unfold descend
    rw [hfind]
    simp only
    by_cases hb : (q >>> lvl) % 2 = 0
    · simp only [hb, beq_self_eq_true, ↓reduceIte]
      exact descend_nodeD hdb log hdig lvl (2 * idx) q hinL (by omega)
    · simp only [show ((q >>> lvl) % 2 == 0) = false by simpa using hb, Bool.false_eq_true, ↓reduceIte]
      exact descend_nodeD hdb log hdig lvl (2 * idx + 1) q hinR (by omega)

theorem nodeCalls_leaf_sub : ∀ (lvl idx q : Nat), q >>> lvl = idx →
    ∀ c ∈ nodeCalls db r sym 0 q, c ∈ nodeCalls db r sym lvl idx
  | 0, idx, q, h, c, hc => by simp only [Nat.shiftRight_zero] at h; subst h; exact hc
  | lvl + 1, idx, q, h, c, hc => by
    have hq := shiftRight_succ_eq q lvl
    rw [h] at hq
    simp only [nodeCalls]
    refine List.mem_cons_of_mem _ ?_
    by_cases hb : (q >>> lvl) % 2 = 0
    · exact List.mem_append_left _ (nodeCalls_leaf_sub lvl (2 * idx) q (by omega) c hc)
    · exact List.mem_append_right _ (nodeCalls_leaf_sub lvl (2 * idx + 1) q (by omega) c hc)

/-- **The honest extraction.** At every digest width `db ≤ 48`: if a log of permutation calls
holds the calls that build the stage-`0` tree of the word `sym` (`treeCalls`) and no two of its
calls have the same first `db` output bytes or the same output capacity, `extract0` reads `sym`
off the log under the tree's root, at every position of the code. -/
theorem extract0_treeRoot (hdb : db ≤ 48) (log : Log) (hin : ∀ c ∈ treeCalls db r sym, c ∈ log)
    (hdig : ∀ e ∈ log, ∀ e' ∈ log, (output e.2).take db = (output e'.2).take db → e = e')
    (hcap : ∀ e ∈ log, ∀ e' ∈ log, capacity e.2 = capacity e'.2 → e = e')
    (hf : r.folds.headD 0 ≤ d0 r) (i : Nat) (hi : i < 2 ^ d0 r) :
    extract0 db r log (treeRoot db r sym) i = sym i := by
  have hW : 0 < fiberWidth r := Nat.two_pow_pos _
  let q := i / fiberWidth r
  have hq : q >>> (d0 r - r.folds.headD 0) = 0 := by
    rw [Nat.shiftRight_eq_div_pow]
    apply Nat.div_eq_of_lt
    show i / 2 ^ r.folds.headD 0 < _
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, Nat.sub_add_cancel hf]
    exact hi
  have hleaf : ∀ c ∈ nodeCalls db r sym 0 q, c ∈ log := fun c hc =>
    hin c (nodeCalls_leaf_sub db r sym _ 0 q hq c hc)
  unfold extract0
  simp only
  rw [show treeRoot db r sym = nodeD db r sym (d0 r - r.folds.headD 0) 0 from rfl,
    descend_nodeD db r sym hdb log hdig _ 0 q hin hq]
  simp only
  rw [leafPayload_eq db r sym hdb log q hleaf hdig hcap]
  simp only
  have hm : i % fiberWidth r < fiberWidth r := Nat.mod_lt _ hW
  rw [List.getD_eq_getElem?_getD, fiber, List.getElem?_map, List.getElem?_range hm]
  simp only [Option.map_some, Option.getD_some]
  congr 1
  rw [Nat.mul_comm]
  exact Nat.div_add_mod i _

end Tree

/-- **The honest extraction at the codeword `pcs::commit` writes**: at every digest width
`db ≤ 48`, under the root of the stage-`0` tree of `codeword0 r w`, a log holding that tree's
calls, with no two calls of equal first `db` output bytes or output capacity, gives back symbol `i`
of the codeword (its first limb). -/
theorem extract0_codeword0 [Permutation] (db : Nat) (hdb : db ≤ 48) (r : Row) (w : Nat → GF2_64) (log : Log)
    (hin : ∀ c ∈ treeCalls db r (fun i => limb ((codeword0 r w).getD i zero) 0), c ∈ log)
    (hdig : ∀ e ∈ log, ∀ e' ∈ log, (output e.2).take db = (output e'.2).take db → e = e')
    (hcap : ∀ e ∈ log, ∀ e' ∈ log, capacity e.2 = capacity e'.2 → e = e')
    (hf : r.folds.headD 0 ≤ d0 r) (i : Nat) (hi : i < 2 ^ d0 r) :
    extract0 db r log (treeRoot db r (fun i => limb ((codeword0 r w).getD i zero) 0)) i =
      limb ((codeword0 r w).getD i zero) 0 :=
  extract0_treeRoot db r _ hdb log hin hdig hcap hf i hi

#assert_std_axioms byte_xor getLane_xorLane byteAt_xorByteKs output_eq byteAt_xorList absorbWith_full
  byteAt_finalIn output_finalIn spongeWith_eq chainBack_inAt flatten_blocks gfOf_gfBytes hashNode_eq
  output_nodeIn leafPayload_eq descend_nodeD extract0_treeRoot extract0_codeword0

end Dsig.Spine.OpeningExtractHonest
