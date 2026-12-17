import PanZk.WitnessedCall.RecordChain
import PanZk.WitnessedCall.RecordRoot

/-! # `PanZk.WitnessedCall.RecordChunk` — the record region `chunk`, and the record book

`chunk_satisfies`: the emitted `chunk` region satisfies `chunkC`. One run of `chunk` takes the
record's state from `RecSoFar` at ciphertext byte `y` (a multiple of 64) to `RecSoFar` at
`y + 64` and hands it to the next `chunk` (more chunks left) or to `rec_end` (the last one):

* the hosted ChaCha20 block runs on the record's key, its nonce and the block counter `1 + y / 64`
  (`chunk_ins`; the region's `nlo ^^^ ctr` is the counter under the nonce's first four bytes), so
  its outputs are the record's plaintext words `y / 8 .. y / 8 + 8` (`chachaBlock_bridge`,
  `ptWord_chunk`);
* each of the four Poly1305 cells is one step of RFC 8439's accumulator inside the ciphertext and
  changes nothing past it (`polyCell_acc`);
* the chain digest takes one more chunk (`chainChunks_step`: `chainChunks` reads only the chunks
  it is asked for);
* each of the eight plaintext words passes `checkWord` (`checkWordW_streamByte`,
  `checkWordW_padByte`), the ciphertext bytes past the ciphertext's length are zero, and the type
  accumulator gains the type byte when it lies in this chunk (`typAcc_step`).

`chunk_post` states this over the words `sop_bvcgen` leaves; `chunk_satisfies` is
`sop_bvcgen (kernel)` and one `exact` into it.

`recordBook_sound`: with `kdf_satisfies`, `root_satisfies`, `start_satisfies`, `chunk_satisfies`
and `end_satisfies`, every status-0 root record of `recordBook` satisfies `rootC`, given
`checkBookAnchors recordBook 0 = true`. -/

namespace PanZk.WitnessedCall.RecordBook

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmRefine (maskOf SRec)
open PanZk.Zkvm.WordCompile (ShiftOp)
open PanZk.WitnessedCall.Text (streamByte streamBytes byteOf byteOf_lt)

set_option autoImplicit false

/-! ## 1. The chain digest, one chunk further -/

theorem slice_map_range (f : Nat → Nat) (n a b : Nat) (h : a + b ≤ n) :
    slice ((List.range n).map f) a b = (List.range b).map fun i => f (a + i) := by
  apply List.ext_getElem
  · simp [slice]; omega
  · intro i h1 h2
    simp [slice, List.getElem_take, List.getElem_drop]

theorem chainChunks_succ (H : Hash8) (d : List (BitVec 64)) (pad : Bytes) (k : Nat) :
    chainChunks H d pad (k + 1) =
      H (H (chainChunks H d pad k ++ (chunkWords (slice pad (64 * k) 64)).take 4) ++
        (chunkWords (slice pad (64 * k) 64)).drop 4) := by
  unfold chainChunks
  rw [List.range_succ, List.foldl_append]
  rfl

/-- `chainChunks` through `k` chunks reads only those chunks. -/
theorem chainChunks_congr (H : Hash8) (d : List (BitVec 64)) (pad pad' : Bytes) : ∀ k,
    (∀ j < k, slice pad (64 * j) 64 = slice pad' (64 * j) 64) → chainChunks H d pad k = chainChunks H d pad' k
  | 0, _ => rfl
  | k + 1, h => by
    rw [chainChunks_succ, chainChunks_succ, chainChunks_congr H d pad pad' k (fun j hj => h j (by omega)),
      h k (by omega)]

/-- **One chunk more.** The chain digest through the first `y + 64` bytes of a byte map is the
digest through the first `y` bytes, hashed with the next chunk's two halves. -/
theorem chainChunks_step (H : Hash8) (d : List (BitVec 64)) (f : Nat → Nat) (y : Nat) (hy : y % 64 = 0) :
    chainChunks H d ((List.range (y + 64)).map f) ((y + 64) / 64) =
      H (H (chainChunks H d ((List.range y).map f) (y / 64) ++
          (chunkWords ((List.range 64).map fun i => f (y + i))).take 4) ++
        (chunkWords ((List.range 64).map fun i => f (y + i))).drop 4) := by
  rw [show (y + 64) / 64 = y / 64 + 1 by omega, chainChunks_succ,
    chainChunks_congr H d _ ((List.range y).map f) (y / 64) (fun j hj => by
      rw [slice_map_range _ _ _ _ (by omega), slice_map_range _ _ _ _ (by omega)]),
    slice_map_range _ _ _ _ (by omega), show 64 * (y / 64) = y by omega]

theorem leWords_map_range : ∀ (k : Nat) (g : Nat → Nat),
    leWords k ((List.range (8 * k)).map g) =
      (List.range k).map fun t => BitVec.ofNat 64 (leNat ((List.range 8).map fun j => g (8 * t + j)))
  | 0, _ => rfl
  | k + 1, g => by
    have h8 : ((List.range 8).map g).length = 8 := by rw [List.length_map, List.length_range]
    rw [leWords, show 8 * (k + 1) = 8 + 8 * k by omega, List.range_add, List.map_append, List.map_map,
      List.take_left' h8, List.drop_left' h8, leWords_map_range k, (List.range_succ_eq_map (n := k)), List.map_cons,
      List.map_map]
    have e0 : (fun j => g (8 * 0 + j)) = g := funext fun j => by rw [Nat.mul_zero, Nat.zero_add]
    rw [e0]
    refine congrArg (List.cons _) (List.map_congr_left fun t _ => ?_)
    have e1 : (fun j => (g ∘ fun x => 8 + x) (8 * t + j)) = (fun j => g (8 * (t + 1) + j)) :=
      funext fun j => by show g (8 + (8 * t + j)) = g (8 * (t + 1) + j); congr 1; omega
    show BitVec.ofNat 64 (leNat ((List.range 8).map fun j => (g ∘ fun x => 8 + x) (8 * t + j))) =
      BitVec.ofNat 64 (leNat ((List.range 8).map fun j => g (8 * (t + 1) + j)))
    rw [e1]

/-! ## 2. Words of a chunk -/

/-- A word is the little-endian value of its eight bytes, as a number. -/
theorem leNat_word8 (w : BitVec 64) (f : Nat → Nat) (h : ∀ k < 8, f k = byteOf w k) :
    leNat ((List.range 8).map f) = w.toNat := by
  have hw := word_of_bytes w f h
  have hr : ByteRange ((List.range 8).map f) := by
    intro b hb
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hb
    rw [h k (List.mem_range.mp hk)]
    exact byteOf_lt _ _
  have hlt : leNat ((List.range 8).map f) < 2 ^ 64 := by
    have := leNat_lt _ hr; simpa using this
  rw [← hw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

/-- Sixteen bytes, two words. -/
theorem leNat_word16 (w0 w1 : BitVec 64) (f : Nat → Nat) (h0 : ∀ k < 8, f k = byteOf w0 k)
    (h1 : ∀ k < 8, f (8 + k) = byteOf w1 k) :
    leNat ((List.range 16).map f) = w0.toNat + 2 ^ 64 * w1.toNat := by
  rw [show 16 = 8 + 8 from rfl, List.range_add, List.map_append, List.map_map, leNat_append,
    leNat_word8 w0 f h0, leNat_word8 w1 (f ∘ fun x => 8 + x) (fun k hk => h1 k hk)]
  simp

/-- The record's header cell, from a chunk's first cell and its ciphertext byte `y`. -/
theorem hp_cell (a0 : BitVec 64) (y j : Nat) :
    a0 - BitVec.ofNat 64 (1 + y / 16) + 1 + BitVec.ofNat 64 (y / 16 + j) = a0 + BitVec.ofNat 64 j := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, show (1 : BitVec 64).toNat = 1 from rfl]
  omega

/-! ## 3. Poly1305, one cell -/

/-- One Poly1305 cell of `chunk`: stepped when the cell's first byte `yi` is inside the ciphertext,
kept otherwise. -/
def polyCellW (x : Nat → BitVec 64) (h : BitVec 64 × BitVec 64 × BitVec 64) (yi m0 m1 : BitVec 64) :
    BitVec 64 × BitVec 64 × BitVec 64 :=
  (muxVal64 (ltuMask64 yi (x 31)) (polyStepW h.1 h.2.1 h.2.2 (x 26) (x 27) (x 28) m0 m1).1 h.1,
    muxVal64 (ltuMask64 yi (x 31)) (polyStepW h.1 h.2.1 h.2.2 (x 26) (x 27) (x 28) m0 m1).2.1 h.2.1,
    muxVal64 (ltuMask64 yi (x 31)) (polyStepW h.1 h.2.1 h.2.2 (x 26) (x 27) (x 28) m0 m1).2.2 h.2.2)

/-- **A Poly1305 cell.** An accumulator congruent to `polyAcc` over the header block and the
padded ciphertext's first `min yi n16` bytes (`n16` the ciphertext padded to 16 bytes), after
`chunk`'s cell at byte `yi`, is congruent to it over the first `min (yi + 16) n16` bytes. -/
theorem polyCell_acc (x : Nat → BitVec 64) (X : Nat) (A : Bytes) (hA : A.length = 16) (f : Nat → Nat) (n yi : Nat)
    (hyi : yi % 16 = 0) (hn : (x 31).toNat = n)
    (hr0 : x 26 = BitVec.ofNat 64 (polyClamp X % 2 ^ 64)) (hr1 : x 27 = BitVec.ofNat 64 (polyClamp X / 2 ^ 64))
    (hs1 : x 28 = BitVec.ofNat 64 (polyClamp X / 2 ^ 64 + polyClamp X / 2 ^ 64 / 4))
    (h : BitVec 64 × BitVec 64 × BitVec 64) (hh2 : h.2.2.toNat ≤ 4)
    (hacc : polyVal h.1 h.2.1 h.2.2 % polyP =
      polyAcc (polyClamp X) (1 + yi / 16) (A ++ (List.range (min yi (16 * ((n + 15) / 16)))).map f) 0 % polyP)
    (yv m0 m1 : BitVec 64) (hyv : yv.toNat = yi)
    (hm : m0.toNat + 2 ^ 64 * m1.toNat = leNat ((List.range 16).map fun i => f (yi + i))) :
    polyVal (polyCellW x h yv m0 m1).1 (polyCellW x h yv m0 m1).2.1 (polyCellW x h yv m0 m1).2.2 % polyP =
      polyAcc (polyClamp X) (1 + (yi + 16) / 16)
        (A ++ (List.range (min (yi + 16) (16 * ((n + 15) / 16)))).map f) 0 % polyP ∧
    (polyCellW x h yv m0 m1).2.2.toNat ≤ 4 := by
  unfold polyCellW
  simp only [mux_bit, ltu_bit, hyv, hn]
  by_cases hin : yi < n
  · simp only [hin, decide_true, ↓reduceIte]
    rw [Nat.min_eq_left (show yi ≤ 16 * ((n + 15) / 16) by omega)] at hacc
    have st := polyStepW_acc X (1 + yi / 16) (1 + yi / 16) (A ++ (List.range yi).map f)
      ((List.range 16).map fun i => f (yi + i)) h.1 h.2.1 h.2.2 (x 26) (x 27) (x 28) m0 m1 hh2 hr0 hr1 hs1 hacc
      (by simp [hA]; omega) (Nat.le_refl _) (by simp) hm
    rw [Nat.min_eq_left (show yi + 16 ≤ 16 * ((n + 15) / 16) by omega),
      show 1 + (yi + 16) / 16 = 1 + yi / 16 + 1 by omega, List.range_add, List.map_append, List.map_map,
      ← List.append_assoc]
    exact st
  · simp only [hin, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [Nat.min_eq_right (show 16 * ((n + 15) / 16) ≤ yi by omega)] at hacc
    rw [Nat.min_eq_right (show 16 * ((n + 15) / 16) ≤ yi + 16 by omega),
      show 1 + (yi + 16) / 16 = (1 + yi / 16) + 1 by omega, polyAcc_more _ _ _ _ _ (by simp [hA]; omega)]
    exact ⟨hacc, hh2⟩

/-! ## 4. The type accumulator -/

theorem typByte_bit (v q j : Nat) (hv : v < 256) (hj : j < 64) :
    (BitVec.ofNat 64 (v * 2 ^ (8 * q))).getLsbD j = (decide (j / 8 = q) && v.testBit (j % 8)) := by
  rw [BitVec.getLsbD_ofNat, decide_eq_true hj, Bool.true_and, Nat.testBit_mul_two_pow]
  by_cases h1 : j / 8 = q
  · rw [decide_eq_true (show 8 * q ≤ j by omega), decide_eq_true h1, show j - 8 * q = j % 8 by omega]
  · rw [decide_eq_false h1, Bool.false_and]
    by_cases h2 : 8 * q ≤ j
    · rw [decide_eq_true h2, Bool.true_and]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hv
        ((show (256 : Nat) = 2 ^ 8 from rfl) ▸ Nat.pow_le_pow_right (by decide) (by omega)))
    · rw [decide_eq_false h2, Bool.false_and]

/-- **The type accumulator, one word further.** The accumulator holding the type byte `v` at its
place once record byte `L` is before `Y`, or'd with a word whose bits are those of the plaintext
word at `Y` on byte `L` (`checkWordW_tb`), holds it once `L` is before `Y + 8`. -/
theorem typAcc_step (Y L v : Nat) (hY : Y % 8 = 0) (hv : v < 256) (ptw T : BitVec 64)
    (hT : ∀ j < 64, T.getLsbD j = (ptw.getLsbD j && decide (Y + j / 8 = L)))
    (hpw : Y ≤ L → L < Y + 8 → byteOf ptw (L - Y) = v) :
    ((if L < Y then BitVec.ofNat 64 (v * 2 ^ (8 * (L % 8))) else 0#64) ||| T) =
      if L < Y + 8 then BitVec.ofNat 64 (v * 2 ^ (8 * (L % 8))) else 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.getLsbD_or, hT j hj]
  have hb : ptw.getLsbD j = (byteOf ptw (j / 8)).testBit (j % 8) := by
    rw [testBit_byteOf _ _ _ (Nat.mod_lt _ (by decide)), Nat.div_add_mod]
  by_cases h1 : L < Y
  · rw [if_pos h1, if_pos (by omega), decide_eq_false (show Y + j / 8 ≠ L by omega), Bool.and_false, Bool.or_false]
  · rw [if_neg h1, BitVec.getLsbD_zero, Bool.false_or]
    by_cases h2 : L < Y + 8
    · rw [if_pos h2, typByte_bit _ _ _ hv hj, hb]
      by_cases h3 : Y + j / 8 = L
      · rw [decide_eq_true h3, decide_eq_true (show j / 8 = L % 8 by omega), Bool.and_true, Bool.true_and,
          show j / 8 = L - Y by omega, hpw (by omega) h2]
      · rw [decide_eq_false h3, decide_eq_false (show j / 8 ≠ L % 8 by omega), Bool.and_false, Bool.false_and]
    · rw [if_neg h2, BitVec.getLsbD_zero, decide_eq_false (show Y + j / 8 ≠ L by omega), Bool.and_false]

/-! ## 5. `chunk`'s operations -/

/-- `checkWord` as `chunk` runs it on the plaintext word `pt`, the previous one and the record
byte `yv`, under the carried words `x`. -/
def chunkCW (mem : Heap) (x : Nat → BitVec 64) (pt prev yv : BitVec 64) : BitVec 64 × BitVec 64 × BitVec 64 :=
  checkWordW mem pt prev yv (x 39) (x 40) (x 41) (x 48) (x 43) (x 44) (x 42) (x 15) (x 49) (x 31) (x 32)

/-- The record byte of `chunk`'s plaintext word `t`. -/
def chunkY (x : Nat → BitVec 64) (t : Nat) : BitVec 64 :=
  if t = 0 then x 37 else x 37 + BitVec.ofNat 64 (8 * t)

/-- The plaintext word before `chunk`'s word `t`: the carried one for `t = 0`. -/
def chunkPrev (x : Nat → BitVec 64) (p : Nat → BitVec 64) (t : Nat) : BitVec 64 :=
  if t = 0 then x 38 else p (t - 1)

/-- `checkWord` on `chunk`'s plaintext word `t` (`p t`). -/
def chunkCWt (mem : Heap) (x : Nat → BitVec 64) (p : Nat → BitVec 64) (t : Nat) : BitVec 64 × BitVec 64 × BitVec 64 :=
  chunkCW mem x (p t) (chunkPrev x p t) (chunkY x t)

/-- The failure word after `chunk`'s word `t`: `checkWord`'s failures and the ciphertext word's
bytes past the ciphertext. -/
def chunkBad1 (mem : Heap) (x : Nat → BitVec 64) (p : Nat → BitVec 64) (c : List (BitVec 64)) (bad : BitVec 64)
    (t : Nat) : BitVec 64 :=
  (bad ||| (chunkCWt mem x p t).1) ||| (c.getD t 0#64 &&& ~~~(chunkCWt mem x p t).2.2)

/-- `chunk`'s failure word over its eight plaintext words `p` and ciphertext words `c`. -/
def chunkBadW (mem : Heap) (x : Nat → BitVec 64) (p : Nat → BitVec 64) (c : List (BitVec 64)) : BitVec 64 :=
  chunkBad1 mem x p c (chunkBad1 mem x p c (chunkBad1 mem x p c (chunkBad1 mem x p c (chunkBad1 mem x p c
    (chunkBad1 mem x p c (chunkBad1 mem x p c (chunkBad1 mem x p c 0#64 0) 1) 2) 3) 4) 5) 6) 7

/-- `chunk`'s type accumulator after its eight plaintext words. -/
def chunkTypW (mem : Heap) (x : Nat → BitVec 64) (p : Nat → BitVec 64) : BitVec 64 :=
  ((((((((x 45 ||| (chunkCWt mem x p 0).2.1) ||| (chunkCWt mem x p 1).2.1) ||| (chunkCWt mem x p 2).2.1) |||
    (chunkCWt mem x p 3).2.1) ||| (chunkCWt mem x p 4).2.1) ||| (chunkCWt mem x p 5).2.1) |||
    (chunkCWt mem x p 6).2.1) ||| (chunkCWt mem x p 7).2.1)

/-- The carried state `chunk` passes on: the chain digest, the accumulator, the block counter and
`y` one chunk further, the last plaintext word, the type accumulator and plaintext word 0. -/
def chunkCarry (x : Nat → BitVec 64) (d0 d1 d2 d3 h0 h1 h2 prev ta pt0 : BitVec 64) : List (BitVec 64) :=
  [x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7, x 8, x 9, x 10, d0, d1, d2, d3, x 15, x 16, x 17, x 18, x 19,
    x 20, x 21, x 22, h0, h1, h2, x 26, x 27, x 28, x 29, x 30, x 31, x 32, x 33, x 34, x 35, x 36 + 1#64,
    x 37 + 64#64, prev, x 39, x 40, x 41, x 42, x 43, x 44, ta, pt0, x 47, x 48, x 49, x 50]

theorem chunkBad1_zero (mem : Heap) (x : Nat → BitVec 64) (p : Nat → BitVec 64) (c : List (BitVec 64))
    (bad : BitVec 64) (t : Nat) (h : chunkBad1 mem x p c bad t = 0#64) :
    bad = 0#64 ∧ (chunkCWt mem x p t).1 = 0#64 ∧ (c.getD t 0#64 &&& ~~~(chunkCWt mem x p t).2.2) = 0#64 := by
  unfold chunkBad1 at h
  obtain ⟨h1, h2⟩ := BitVec.or_eq_zero_iff.mp h
  obtain ⟨h3, h4⟩ := BitVec.or_eq_zero_iff.mp h1
  exact ⟨h3, h4, h2⟩

theorem chunkBadW_zero (mem : Heap) (x : Nat → BitVec 64) (p : Nat → BitVec 64) (c : List (BitVec 64))
    (h : chunkBadW mem x p c = 0#64) :
    ∀ t < 8, (chunkCWt mem x p t).1 = 0#64 ∧ (c.getD t 0#64 &&& ~~~(chunkCWt mem x p t).2.2) = 0#64 := by
  unfold chunkBadW at h
  obtain ⟨h, a7, b7⟩ := chunkBad1_zero _ _ _ _ _ _ h
  obtain ⟨h, a6, b6⟩ := chunkBad1_zero _ _ _ _ _ _ h
  obtain ⟨h, a5, b5⟩ := chunkBad1_zero _ _ _ _ _ _ h
  obtain ⟨h, a4, b4⟩ := chunkBad1_zero _ _ _ _ _ _ h
  obtain ⟨h, a3, b3⟩ := chunkBad1_zero _ _ _ _ _ _ h
  obtain ⟨h, a2, b2⟩ := chunkBad1_zero _ _ _ _ _ _ h
  obtain ⟨h, a1, b1⟩ := chunkBad1_zero _ _ _ _ _ _ h
  obtain ⟨_, a0, b0⟩ := chunkBad1_zero _ _ _ _ _ _ h
  intro t ht
  match t, ht with
  | 0, _ => exact ⟨a0, b0⟩ | 1, _ => exact ⟨a1, b1⟩ | 2, _ => exact ⟨a2, b2⟩ | 3, _ => exact ⟨a3, b3⟩
  | 4, _ => exact ⟨a4, b4⟩ | 5, _ => exact ⟨a5, b5⟩ | 6, _ => exact ⟨a6, b6⟩ | 7, _ => exact ⟨a7, b7⟩

theorem chunkY_toNat (x : Nat → BitVec 64) (t : Nat) (h : (x 37).toNat + 8 * t < 2 ^ 64) :
    (chunkY x t).toNat = (x 37).toNat + 8 * t := by
  unfold chunkY
  split
  · subst_vars; rfl
  · rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega

theorem chunkCarry_lt11 (x : Nat → BitVec 64) (d0 d1 d2 d3 h0 h1 h2 prev ta pt0 : BitVec 64) (i : Nat) (hi : i < 11) :
    cw (chunkCarry x d0 d1 d2 d3 h0 h1 h2 prev ta pt0) i = x i := by
  match i, hi with
  | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl | 5, _ => rfl | 6, _ => rfl
  | 7, _ => rfl | 8, _ => rfl | 9, _ => rfl | 10, _ => rfl

theorem hp_next (a0 : BitVec 64) (y : Nat) :
    a0 + 4#64 - BitVec.ofNat 64 (1 + (y + 64) / 16) = a0 - BitVec.ofNat 64 (1 + y / 16) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-! ## 6. One chunk of a record -/

/-- **What `chunk` establishes for its successor.** From `RecSoFar` at ciphertext byte `y` on the
chunk's first cell `a0` (with at least one chunk left), the chunk's operations (the hosted block
`w` on the record's key, nonce and counter and the chunk's cells, the four Poly1305 cells, the two
chain hashes, a zero failure word) give `RecSoFar` at `y + 64` on the next cell for the carried
state `chunkCarry`. -/
theorem chunk_recSoFar (H : Hash8) (mem : Heap) (a0 a1 : BitVec 64) (x : Nat → BitVec 64) (s : Bytes)
    (dg0 : List (BitVec 64)) (hs : Secret32 s) (hkey : KeyIn ((List.range 51).map x) s)
    (hR : RecSoFar H mem a0 ((List.range 51).map x) s dg0) (ha1 : 0 < a1.toNat)
    (hcount : a1.toNat + (x 37).toNat / 64 = ctCells (x 31).toNat / 4)
    (c0 c1 c2 c3 c4 c5 c6 c7 : BitVec 64)
    (hm0 : mem a0 = (c0, c1)) (hm1 : mem (a0 + 1#64) = (c2, c3)) (hm2 : mem (a0 + 2#64) = (c4, c5))
    (hm3 : mem (a0 + 3#64) = (c6, c7))
    (w : Nat → BitVec 64) (hsat : PanZk.Zkvm.SemVmChaCha.chachaBlock.val.Sat w)
    (hin : ∀ i < 14, w i = [x 0, x 1, x 2, x 3, x 34 ^^^ x 36, x 35, c0, c1, c2, c3, c4, c5, c6, c7].getD i 0#64)
    (g1 g2 g3 g4 : BitVec 64 × BitVec 64 × BitVec 64)
    (hg1 : g1 = polyCellW x (x 23, x 24, x 25) (x 37) c0 c1) (hg2 : g2 = polyCellW x g1 (x 37 + 16#64) c2 c3)
    (hg3 : g3 = polyCellW x g2 (x 37 + 32#64) c4 c5) (hg4 : g4 = polyCellW x g3 (x 37 + 48#64) c6 c7)
    (e0 e1 e2 e3 d0 d1 d2 d3 : BitVec 64)
    (hh1 : [e0, e1, e2, e3] = H [x 11, x 12, x 13, x 14, c0, c1, c2, c3])
    (hh2 : [d0, d1, d2, d3] = H [e0, e1, e2, e3, c4, c5, c6, c7])
    (hbad : chunkBadW mem x (fun t => w (174 + t)) [c0, c1, c2, c3, c4, c5, c6, c7] = 0#64) :
    RecSoFar H mem (a0 + 4#64)
      (chunkCarry x d0 d1 d2 d3 g4.1 g4.2.1 g4.2.2 (w 181) (chunkTypW mem x fun t => w (174 + t))
        (muxVal64 (isZeroMask64 (x 37)) (w 174) (x 46))) s dg0 := by
  have hx : ∀ k < 51, cw ((List.range 51).map x) k = x k := fun k hk => cw_range x 51 k hk
  obtain ⟨hy64, hyle, hn16, hLn, htyps, hmh, hhdr, hnw, hctr, hr0, hr1, hs1, hsk, hacc, hh2', hdg, hstr, hpad,
    hzero, hta, hprev, hpt0, hsb, hk0, hlowM, hon, hls, hl1⟩ := hR
  have hsb' : ∀ j < 3, x (39 + j) = if ((cw ((List.range 51).map x) iPos).toNat % 8).testBit j
      then BitVec.allOnes 64 else 0#64 := by
    intro j hj
    have := hsb j hj
    rwa [hx _ (by simp only [iSb]; omega)] at this
  rw [cws_eq4] at hdg
  rw [cws_eq2] at hsk
  simp (disch := decide) only [hx] at hy64 hyle hn16 hLn htyps hmh hhdr hnw hctr hr0 hr1 hs1 hsk hacc
  simp (disch := decide) only [hx] at hh2' hdg hstr hpad hzero hta hprev hpt0 hsb' hk0 hlowM hon hls hl1
  simp only [iY, iCt, iL, iTyp, iHdr] at hy64 hyle hn16 hLn htyps hmh hhdr
  simp only [iY, iSeq, iNlo, iNhi, iCtr, iR0, iR1, iS1] at hnw hctr hr0 hr1 hs1
  simp only [iY, iCt, iSeq, iSk, iH, Nat.reduceAdd] at hsk hacc
  simp only [iY, iL, iTyp, iPos, iSeq, iH, iDg, iBase, Nat.reduceAdd] at hh2' hdg hstr
  simp only [iY, iCt, iL, iSeq, iTypAcc] at hpad hzero hta
  simp only [iY, iSeq, iPrev, iPt0] at hprev hpt0
  simp only [iL, iTyp, iPos, iK0, iLowM, iOn, iLs, iL1] at hsb' hk0 hlowM hon hls hl1
  obtain ⟨hkl, hkb, hivl, hivb, _⟩ := keySched_bytes s hs
  obtain ⟨hK, _, _, _⟩ := keyIn_words _ _ hkey
  simp (disch := omega) only [cw_range] at hK
  -- the carried state passed on
  generalize hCd : chunkCarry x d0 d1 d2 d3 g4.1 g4.2.1 g4.2.2 (w 181) (chunkTypW mem x fun t => w (174 + t))
    (muxVal64 (isZeroMask64 (x 37)) (w 174) (x 46)) = C
  have eY : cw C iY = x 37 + 64#64 := by rw [← hCd]; rfl
  have eCt : cw C iCt = x 31 := by rw [← hCd]; rfl
  have eL : cw C iL = x 32 := by rw [← hCd]; rfl
  have eTyp : cw C iTyp = x 33 := by rw [← hCd]; rfl
  have ePos : cw C iPos = x 16 := by rw [← hCd]; rfl
  have eSeq : cw C iSeq = x 6 := by rw [← hCd]; rfl
  have eBase : cw C iBase = x 15 := by rw [← hCd]; rfl
  have eHdr : cw C iHdr = x 47 := by rw [← hCd]; rfl
  have eNlo : cw C iNlo = x 34 := by rw [← hCd]; rfl
  have eNhi : cw C iNhi = x 35 := by rw [← hCd]; rfl
  have eCtr : cw C iCtr = x 36 + 1#64 := by rw [← hCd]; rfl
  have eR0 : cw C iR0 = x 26 := by rw [← hCd]; rfl
  have eR1 : cw C iR1 = x 27 := by rw [← hCd]; rfl
  have eS1 : cw C iS1 = x 28 := by rw [← hCd]; rfl
  have eSk : cws C iSk 2 = [x 29, x 30] := by rw [← hCd]; rfl
  have eH0 : cw C iH = g4.1 := by rw [← hCd]; rfl
  have eH1 : cw C (iH + 1) = g4.2.1 := by rw [← hCd]; rfl
  have eH2 : cw C (iH + 2) = g4.2.2 := by rw [← hCd]; rfl
  have eDg : cws C iDg 4 = [d0, d1, d2, d3] := by rw [← hCd]; rfl
  have eTA : cw C iTypAcc = chunkTypW mem x (fun t => w (174 + t)) := by rw [← hCd]; rfl
  have ePrev : cw C iPrev = w 181 := by rw [← hCd]; rfl
  have ePt0 : cw C iPt0 = muxVal64 (isZeroMask64 (x 37)) (w 174) (x 46) := by rw [← hCd]; rfl
  have eSb : ∀ j < 3, cw C (iSb + j) = x (39 + j) := by
    intro j hj; rw [← hCd]
    match j, hj with
    | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl
  have eK0 : cw C iK0 = x 42 := by rw [← hCd]; rfl
  have eLowM : cw C iLowM = x 43 := by rw [← hCd]; rfl
  have eOn : cw C iOn = x 44 := by rw [← hCd]; rfl
  have eLs : cw C iLs = x 48 := by rw [← hCd]; rfl
  have eL1 : cw C iL1 = x 49 := by rw [← hCd]; rfl
  -- the sizes
  obtain ⟨y, hyv⟩ : ∃ y, (x 37).toNat = y := ⟨_, rfl⟩
  obtain ⟨n, hnv⟩ : ∃ n, (x 31).toNat = n := ⟨_, rfl⟩
  obtain ⟨L, hLv⟩ : ∃ L, (x 32).toNat = L := ⟨_, rfl⟩
  obtain ⟨pos, hpv⟩ : ∃ pos, (x 16).toNat = pos := ⟨_, rfl⟩
  simp only [hyv, hnv, hLv, hpv] at hcount hy64 hyle hmh hacc hdg hstr hpad hzero hta hprev hpt0 hctr
  simp only [hnv, hLv, hpv] at hn16 hLn hhdr hls hl1 hsb' hk0 hlowM
  have hyn : y + 64 ≤ 16 * ctCells n := by unfold ctCells at hcount ⊢; omega
  have hyb : y < 2 ^ 20 := by unfold ctCells at hyn; omega
  have hY : (x 37 + 64#64).toNat = y + 64 := by rw [BitVec.toNat_add, hyv]; simp only [BitVec.toNat_ofNat]; omega
  have hYt : ∀ t < 8, (chunkY x t).toNat = y + 8 * t := by
    intro t ht
    rw [chunkY_toNat x t (by omega), hyv]
  have hhp' : a0 + 4#64 - BitVec.ofNat 64 (1 + (y + 64) / 16) = a0 - BitVec.ofNat 64 (1 + y / 16) :=
    hp_next a0 y
  have hM : ∀ j < 4, mem (a0 - BitVec.ofNat 64 (1 + y / 16) + 1 + BitVec.ofNat 64 (y / 16 + j)) =
      ([c0, c1, c2, c3, c4, c5, c6, c7].getD (2 * j) 0#64, [c0, c1, c2, c3, c4, c5, c6, c7].getD (2 * j + 1) 0#64) := by
    intro j hj
    rw [hp_cell a0 y j]
    match j, hj with
    | 0, _ => rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hm0
    | 1, _ => exact hm1
    | 2, _ => exact hm2
    | 3, _ => exact hm3
  generalize hkv : trafficKeyIv realPrimitives s = kv at *
  unfold nonceWords at hnw
  generalize hnon : recordNonce kv.2 (x 6).toNat = nonce at *
  generalize hhp : a0 - BitVec.ofNat 64 (1 + y / 16) = hp at *
  -- the ciphertext cells, byte by byte
  have hCell : ∀ t < 8, (if t % 2 = 1 then (mem (hp + 1 + BitVec.ofNat 64 (y / 16 + t / 2))).2
      else (mem (hp + 1 + BitVec.ofNat 64 (y / 16 + t / 2))).1) = [c0, c1, c2, c3, c4, c5, c6, c7].getD t 0#64 := by
    intro t ht
    rw [hM (t / 2) (by omega)]
    by_cases h1 : t % 2 = 1
    · rw [if_pos h1, show 2 * (t / 2) + 1 = t by omega]
    · rw [if_neg h1, show 2 * (t / 2) = t by omega]
  have hCt : ∀ t < 8, ∀ b < 8, ctByte mem hp (y + 8 * t + b) = byteOf ([c0, c1, c2, c3, c4, c5, c6, c7].getD t 0#64) b := by
    intro t ht b hb
    rw [ctByte, show y + 8 * t + b = 8 * (y / 8 + t) + b by omega, streamByte_word _ _ _ _ hb,
      show (y / 8 + t) % 2 = t % 2 by omega, show (y / 8 + t) / 2 = y / 16 + t / 2 by omega, hCell t ht]
  -- the hosted block: the record's plaintext words
  have hsplit := recordNonce_split kv.2 hivl (x 6).toNat (x 6).isLt
  rw [hnon] at hsplit
  have hnl : nonce.length = 12 := by rw [hsplit]; simp [hivl, beBytes]
  have hn4 : nonce.take 4 = kv.2.take 4 := by rw [hsplit]; simp [hivl]
  have hivdb : ByteRange (kv.2.take 4) := fun b hb => hivb b (List.mem_of_mem_take hb)
  have hiv4 : leNat (nonce.take 4) < 2 ^ 32 := by
    rw [hn4]; exact Nat.lt_of_lt_of_le (leNat_lt_of_len _ hivdb 4 (by simp; omega)) (by decide)
  have hctr32 : 1 + y / 64 < 2 ^ 32 := by omega
  have hc := chachaIns_ctr kv.1 (1 + y / 64) nonce hnl hctr32
  have hinC : ∀ i < 6, w i = chachaIns kv.1 (1 + y / 64) nonce i := by
    intro i hi
    rw [hin i (by omega)]
    match i, hi with
    | 0, _ => rw [chachaIns_key _ _ _ 0 (by decide), ← hK]; rfl
    | 1, _ => rw [chachaIns_key _ _ _ 1 (by decide), ← hK]; rfl
    | 2, _ => rw [chachaIns_key _ _ _ 2 (by decide), ← hK]; rfl
    | 3, _ => rw [chachaIns_key _ _ _ 3 (by decide), ← hK]; rfl
    | 4, _ =>
      rw [hc.1]
      show x 34 ^^^ x 36 = _
      obtain ⟨h34, _⟩ := Prod.mk.inj hnw
      rw [h34]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_xor, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hctr,
        Nat.mod_eq_of_lt (show leNat (nonce.take 4) * 2 ^ 32 < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show 1 + y / 64 + 2 ^ 32 * leNat (nonce.take 4) < 2 ^ 64 by omega), Nat.mul_comm,
        xor_two_pow_mul _ _ _ hctr32, Nat.add_comm]
    | 5, _ =>
      rw [hc.2]
      show x 35 = _
      exact (Prod.mk.inj hnw).2
  have hpw : ∀ t < 8, w (174 + t) = ptWord mem hp kv.1 nonce (y / 8 + t) := by
    intro t ht
    rw [chachaBlock_bridge w hsat kv.1 nonce (1 + y / 64) hinC t ht, ptWord_chunk mem hp kv.1 nonce y t hy64 ht,
      hCell t ht, hin (6 + t) (by omega)]
    match t, ht with
    | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl | 5, _ => rfl | 6, _ => rfl | 7, _ => rfl
  generalize hpt : ptByte mem hp kv.1 nonce = pt at *
  have hW : ∀ t < 8, ∀ k < 8, byteOf (w (174 + t)) k = pt (y + 8 * t + k) := by
    intro t ht k hk
    rw [hpw t ht, byteOf_ptWord _ _ _ _ _ _ hk, hpt, show 8 * (y / 8 + t) + k = y + 8 * t + k by omega]
  have hPrevB : ∀ t < 8, y + 8 * t ≠ 0 → ∀ k < 8,
      byteOf (chunkPrev x (fun t => w (174 + t)) t) k = pt (y + 8 * t - 8 + k) := by
    intro t ht hne k hk
    unfold chunkPrev
    by_cases h0 : t = 0
    · subst h0
      rw [if_pos rfl, hprev, if_neg (by omega), byteOf_ptWord _ _ _ _ _ _ hk, hpt,
        show 8 * (y / 8 - 1) + k = y + 8 * 0 - 8 + k by omega]
    · rw [if_neg h0]
      show byteOf (w (174 + (t - 1))) k = _
      rw [hW (t - 1) (by omega) k hk, show y + 8 * (t - 1) + k = y + 8 * t - 8 + k by omega]
  -- every word passed its checks
  have hA := chunkBadW_zero mem x _ _ hbad
  have hs8 : pos % 8 < 8 := Nat.mod_lt _ (by decide)
  have hsm : ∀ j < 3, x (39 + j) = maskOf ((pos % 8).testBit j) := fun j hj => by rw [hsb' j hj]; rfl
  have hct' : (x 31).toNat = n := hnv
  have hl1' : (x 49).toNat = L + 1 := hl1
  have hl' : (x 32).toNat = L := hLv
  have hYb : ∀ t < 8, (chunkY x t).toNat + 8 < 2 ^ 64 := fun t ht => by rw [hYt t ht]; omega
  -- the type accumulator
  have hV : pt L < 256 := hpt ▸ ptByte_lt _ _ _ _ _
  have stepT : ∀ t < 8, ∀ Y, Y = y + 8 * t →
      ((if L < Y then BitVec.ofNat 64 (pt L * 2 ^ (8 * (L % 8))) else 0#64) ||| (chunkCWt mem x (fun t => w (174 + t)) t).2.1) =
        if L < Y + 8 then BitVec.ofNat 64 (pt L * 2 ^ (8 * (L % 8))) else 0#64 := by
    intro t ht Y hYe
    apply typAcc_step Y L (pt L) (by omega) hV (w (174 + t))
    · intro j hj
      rw [chunkCWt, chunkCW, checkWordW_tb mem _ _ _ _ _ _ _ _ _ _ _ _ _ _ L hl1' hl' (hYb t ht) j hj, hYt t ht, hYe]
    · intro h1 h2
      rw [hW t ht _ (by omega), show y + 8 * t + (L - Y) = L by omega]
  have hTA : chunkTypW mem x (fun t => w (174 + t)) =
      if L < y + 64 then BitVec.ofNat 64 (pt L * 2 ^ (8 * (L % 8))) else 0#64 := by
    unfold chunkTypW
    rw [hta, stepT 0 (by decide) y (by omega), stepT 1 (by decide) _ (by omega), stepT 2 (by decide) _ (by omega),
      stepT 3 (by decide) _ (by omega), stepT 4 (by decide) _ (by omega), stepT 5 (by decide) _ (by omega),
      stepT 6 (by decide) _ (by omega), stepT 7 (by decide) _ (by omega),
      show y + 8 + 8 + 8 + 8 + 8 + 8 + 8 + 8 = y + 64 by omega]
  -- Poly1305
  have hA16 : ([23, 3, 3, (n + 16) / 256, (n + 16) % 256] ++ List.replicate 11 0 : Bytes).length = 16 := rfl
  have hcellv : ∀ i < 4, ([c0, c1, c2, c3, c4, c5, c6, c7].getD (2 * i) 0#64).toNat +
      2 ^ 64 * ([c0, c1, c2, c3, c4, c5, c6, c7].getD (2 * i + 1) 0#64).toNat =
        leNat ((List.range 16).map fun j => ctByte mem hp (y + 16 * i + j)) := by
    intro i hi
    rw [leNat_word16 _ _ _ (fun k hk => by rw [show y + 16 * i + k = y + 8 * (2 * i) + k by omega, hCt _ (by omega) k hk])
      (fun k hk => by rw [show y + 16 * i + (8 + k) = y + 8 * (2 * i + 1) + k by omega, hCt _ (by omega) k hk])]
  have p1 := polyCell_acc x _ _ hA16 (ctByte mem hp) n y (by omega) hnv hr0 hr1 hs1 (x 23, x 24, x 25) hh2' hacc
    (x 37) c0 c1 hyv (by simpa using hcellv 0 (by decide))
  rw [← hg1] at p1
  have p2 := polyCell_acc x _ _ hA16 (ctByte mem hp) n (y + 16) (by omega) hnv hr0 hr1 hs1 g1 p1.2 p1.1
    (x 37 + 16#64) c2 c3 (hYt 2 (by decide)) (by simpa using hcellv 1 (by decide))
  rw [← hg2, show y + 16 + 16 = y + 32 by omega] at p2
  have p3 := polyCell_acc x _ _ hA16 (ctByte mem hp) n (y + 32) (by omega) hnv hr0 hr1 hs1 g2 p2.2 p2.1
    (x 37 + 32#64) c4 c5 (hYt 4 (by decide)) (by simpa using hcellv 2 (by decide))
  rw [← hg3, show y + 32 + 16 = y + 48 by omega] at p3
  have p4 := polyCell_acc x _ _ hA16 (ctByte mem hp) n (y + 48) (by omega) hnv hr0 hr1 hs1 g3 p3.2 p3.1
    (x 37 + 48#64) c6 c7 (hYt 6 (by decide)) (by simpa using hcellv 3 (by decide))
  rw [← hg4, show y + 48 + 16 = y + 64 by omega] at p4
  -- the chain digest
  have hws : chunkWords ((List.range 64).map fun i => ctByte mem hp (y + i)) = [c0, c1, c2, c3, c4, c5, c6, c7] := by
    unfold chunkWords
    rw [show List.range 64 = List.range (8 * 8) from rfl, leWords_map_range]
    apply List.ext_getElem (by simp)
    intro t h1 h2
    simp only [List.getElem_map, List.getElem_range]
    have ht : t < 8 := by simpa using h1
    rw [word_of_bytes _ _ (fun k hk => by rw [← Nat.add_assoc]; exact hCt t ht k hk),
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]
  -- assemble
  unfold RecSoFar
  simp only [eY, eCt, eL, eTyp, ePos, eSeq, eBase, eHdr, eNlo, eNhi, eCtr, eR0, eR1, eS1, eSk, eH0, eH1, eH2, eDg,
    eTA, ePrev, ePt0, eK0, eLowM, eOn, eLs, eL1, hY, hnv, hLv, hpv, hkv, hnon, hhp', hpt]
  refine ⟨by omega, hyn, hn16, hLn, htyps, hmh, hhdr, ?_, ?_, hr0, hr1, hs1, hsk, p4.1, p4.2, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, hk0, hlowM, hon, hls, hl1⟩
  · simp only [nonceWords, hnon]
    exact hnw
  · have e : (x 36 + 1#64).toNat = ((x 36).toNat + 1) % 2 ^ 64 := BitVec.toNat_add _ _
    omega
  · rw [chainChunks_step H dg0 (ctByte mem hp) y hy64, ← hdg, hws]
    show [d0, d1, d2, d3] = H (H [x 11, x 12, x 13, x 14, c0, c1, c2, c3] ++ [c4, c5, c6, c7])
    rw [hh2, ← hh1]
    rfl
  · -- the stream
    intro h23 i hi hw
    by_cases hold : (pos % 8 + i) / 8 < y / 8
    · exact hstr h23 i hi hold
    obtain ⟨t, b, ht, hb, hti⟩ : ∃ t b, t < 8 ∧ b < 8 ∧ pos % 8 + i = y + 8 * t + b :=
      ⟨(pos % 8 + i) / 8 - y / 8, (pos % 8 + i) % 8, by omega, Nat.mod_lt _ (by decide), by omega⟩
    have hon' : x 44 = maskOf true := by simp only [hon, h23]; rfl
    have key := checkWordW_streamByte mem (w (174 + t)) (chunkPrev x (fun t => w (174 + t)) t) (chunkY x t) (x 39)
      (x 40) (x 41) (x 48) (x 43) (x 44) (x 42) (x 15) (x 49) (x 31) (x 32) (pos % 8) L hs8 (hsm 0 (by decide))
      (hsm 1 (by decide)) (hsm 2 (by decide)) hls hlowM hon' (hYb t ht) (by rw [hYt t ht]; omega)
      (by rw [hYt t ht]; omega) (hA t ht).1 b hb (by rw [hYt t ht]; omega) (by rw [hYt t ht]; omega)
    rw [hk0, hYt t ht, show 8 * (pos / 8 + (y + 8 * t) / 8) + b = pos + i by omega] at key
    rw [key]
    by_cases hsb : pos % 8 ≤ b
    · rw [if_pos hsb, hW t ht _ (by omega)]; congr 1; omega
    · rw [if_neg hsb, hPrevB t ht (by omega) _ (by omega)]; congr 1; omega
  · -- the padding after the type byte
    intro i hLi hi
    by_cases hiy : i < y
    · exact hpad i hLi (by omega)
    obtain ⟨t, b, ht, hb, hti⟩ : ∃ t b, t < 8 ∧ b < 8 ∧ i = y + 8 * t + b :=
      ⟨(i - y) / 8, (i - y) % 8, by omega, Nat.mod_lt _ (by decide), by omega⟩
    have key := checkWordW_padByte mem (w (174 + t)) (chunkPrev x (fun t => w (174 + t)) t) (chunkY x t) (x 39)
      (x 40) (x 41) (x 48) (x 43) (x 44) (x 42) (x 15) (x 49) (x 31) (x 32) L n hl1' hct' (hYb t ht) (hA t ht).1 b hb
      (by rw [hYt t ht]; omega) (by rw [hYt t ht]; omega)
    rw [hW t ht b hb] at key
    rw [hti, key]
  · -- the ciphertext bytes past its length
    intro i hni hi
    by_cases hiy : i < y
    · exact hzero i hni hiy
    obtain ⟨t, b, ht, hb, hti⟩ : ∃ t b, t < 8 ∧ b < 8 ∧ i = y + 8 * t + b :=
      ⟨(i - y) / 8, (i - y) % 8, by omega, Nat.mod_lt _ (by decide), by omega⟩
    rw [hti, hCt t ht b hb]
    apply byteOf_zero_of_bits
    intro j hj
    have hz := congrArg (·.getLsbD (8 * b + j)) (hA t ht).2
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero] at hz
    rw [chunkCWt, chunkCW, checkWordW_ltCt mem _ _ _ _ _ _ _ _ _ _ _ _ _ _ n hct' (hYb t ht) (8 * b + j) (by omega),
      hYt t ht, decide_eq_false (show ¬ (y + 8 * t + (8 * b + j) / 8 < n) by omega)] at hz
    simpa [show 8 * b + j < 64 by omega] using hz
  · exact hTA
  · rw [if_neg (show ¬ (y + 64 = 0) by omega), show (y + 64) / 8 - 1 = y / 8 + 7 by omega]
    exact hpw 7 (by decide)
  · rw [if_neg (show ¬ (y + 64 = 0) by omega), mux_bit, isZero_bit]
    by_cases h0 : x 37 = 0#64
    · have hy0 : y = 0 := by rw [← hyv, h0]; rfl
      rw [decide_eq_true h0, if_pos rfl]
      have := hpw 0 (by decide)
      rw [hy0] at this
      exact this
    · have hy0 : y ≠ 0 := fun e => h0 (BitVec.eq_of_toNat_eq (by rw [hyv, e]; rfl))
      rw [decide_eq_false h0, if_neg (by simp), hpt0, if_neg hy0]
  · intro j hj
    rw [eSb j hj]
    exact hsb' j hj

/-! ## 7. `chunk` and the record book -/

/-- **What a status-0 run of `chunk` establishes, over its operations' words.** Stated over the
words `sop_bvcgen` leaves (the four cells, the hosted block's assignment `w`, the four Poly1305
cells, the two chain hashes, the failure word `chunkBadW`, and the calls to `chunk` (more chunks
left) and `rec_end` (the last chunk) with the carried state `chunkCarry`): `chunkC`. -/
theorem chunk_post (H : Hash8) (mem : Heap) (a0 a1 ret : BitVec 64) (x : Nat → BitVec 64)
    (c0 c1 c2 c3 c4 c5 c6 c7 : BitVec 64)
    (hm0 : mem a0 = (c0, c1)) (hm1 : mem (a0 + 1#64) = (c2, c3)) (hm2 : mem (a0 + 2#64) = (c4, c5))
    (hm3 : mem (a0 + 3#64) = (c6, c7))
    (w : Nat → BitVec 64) (hsat : PanZk.Zkvm.SemVmChaCha.chachaBlock.val.Sat w)
    (hin : ∀ i < 14, w i = [x 0, x 1, x 2, x 3, x 34 ^^^ x 36, x 35, c0, c1, c2, c3, c4, c5, c6, c7].getD i 0#64)
    (g1 g2 g3 g4 : BitVec 64 × BitVec 64 × BitVec 64)
    (hg1 : g1 = polyCellW x (x 23, x 24, x 25) (x 37) c0 c1) (hg2 : g2 = polyCellW x g1 (x 37 + 16#64) c2 c3)
    (hg3 : g3 = polyCellW x g2 (x 37 + 32#64) c4 c5) (hg4 : g4 = polyCellW x g3 (x 37 + 48#64) c6 c7)
    (e0 e1 e2 e3 d0 d1 d2 d3 : BitVec 64)
    (hh1 : [e0, e1, e2, e3] = H [x 11, x 12, x 13, x 14, c0, c1, c2, c3])
    (hh2 : [d0, d1, d2, d3] = H [e0, e1, e2, e3, c4, c5, c6, c7])
    (htrap : (neZeroMask64 (chunkBadW mem x (fun t => w (174 + t)) [c0, c1, c2, c3, c4, c5, c6, c7])).getLsbD 0 = false)
    (r1 r2 : BitVec 64)
    (hmore : (neZeroMask64 (a1 - 1#64)).getLsbD 0 = true →
      chunkC H mem (a0 + 4#64) (a1 - 1#64) (chunkCarry x d0 d1 d2 d3 g4.1 g4.2.1 g4.2.2 (w 181)
        (chunkTypW mem x fun t => w (174 + t)) (muxVal64 (isZeroMask64 (x 37)) (w 174) (x 46))) r1)
    (hlast : (isZeroMask64 (a1 - 1#64)).getLsbD 0 = true →
      endC H mem (a0 + 4#64) 0#64 (chunkCarry x d0 d1 d2 d3 g4.1 g4.2.1 g4.2.2 (w 181)
        (chunkTypW mem x fun t => w (174 + t)) (muxVal64 (isZeroMask64 (x 37)) (w 174) (x 46))) r2) :
    chunkC H mem a0 a1 ((List.range 51).map x) ret := by
  intro s dg0 hs hkey hR ha1 hcount
  have hx : ∀ k < 51, cw ((List.range 51).map x) k = x k := fun k hk => cw_range x 51 k hk
  have hb := hR.1
  have hb2 := hR.2.1
  have hb3 := hR.2.2.1
  simp (disch := decide) only [hx] at hcount hb hb2 hb3
  simp only [iY, iCt] at hcount hb hb2 hb3
  have hrec := chunk_recSoFar H mem a0 a1 x s dg0 hs hkey hR ha1 hcount c0 c1 c2 c3 c4 c5 c6 c7 hm0 hm1 hm2 hm3
    w hsat hin g1 g2 g3 g4 hg1 hg2 hg3 hg4 e0 e1 e2 e3 d0 d1 d2 d3 hh1 hh2
    (RecordKdf.eq_zero_of_neZero_bit _ htrap)
  generalize hCd : chunkCarry x d0 d1 d2 d3 g4.1 g4.2.1 g4.2.2 (w 181) (chunkTypW mem x fun t => w (174 + t))
    (muxVal64 (isZeroMask64 (x 37)) (w 174) (x 46)) = C at hrec hmore hlast
  have hKI : KeyIn C s := keyIn_congr _ _ s hkey (fun i hi _ => by
    rw [← hCd, chunkCarry_lt11 _ _ _ _ _ _ _ _ _ _ _ i hi, hx i (by omega)])
  have eY : cw C iY = x 37 + 64#64 := by rw [← hCd]; rfl
  have eCt : cw C iCt = x 31 := by rw [← hCd]; rfl
  have hyb : (x 37).toNat < 2 ^ 20 := by unfold ctCells at hb2; omega
  have hY : (x 37 + 64#64).toNat = (x 37).toNat + 64 := by
    have e : (x 37 + 64#64).toNat = ((x 37).toNat + 64) % 2 ^ 64 := BitVec.toNat_add _ _
    omega
  have hhc : hdrCell (a0 + 4#64) C = hdrCell a0 ((List.range 51).map x) := by
    unfold hdrCell
    rw [eY, hY, hx _ (by decide)]
    exact hp_next a0 _
  have hT : ∀ hp, StateTail H mem hp C s dg0 = StateTail H mem hp ((List.range 51).map x) s dg0 := by
    intro hp
    unfold StateTail
    rw [cws_eq4, cws_eq4]
    simp (disch := decide) only [hx]
    rw [← hCd]
    rfl
  have e1 : (a1 - 1#64).toNat = (2 ^ 64 - 1 + a1.toNat) % 2 ^ 64 := BitVec.toNat_sub _ _
  have ha : a1.toNat < 2 ^ 64 := a1.isLt
  by_cases hm : a1.toNat = 1
  · -- the last chunk: `rec_end`
    have hz : (isZeroMask64 (a1 - 1#64)).getLsbD 0 = true := by
      rw [isZero_bit, decide_eq_true_iff]
      apply BitVec.eq_of_toNat_eq
      rw [e1, hm]
      rfl
    have h := hlast hz s dg0 hs hKI hrec (by
      rw [eY, eCt, hY]; unfold ctCells at hcount ⊢; omega)
    rw [hhc, hT] at h
    exact h
  · -- more chunks: `chunk`
    have hnz : (neZeroMask64 (a1 - 1#64)).getLsbD 0 = true := by
      simp only [neZeroMask64, maskOf_bit0, decide_eq_true_iff]
      intro h0
      have := congrArg BitVec.toNat h0
      rw [e1] at this
      simp only [BitVec.toNat_zero] at this
      omega
    have h := hmore hnz s dg0 hs hKI hrec (by omega) (by
      rw [eY, eCt, hY]; unfold ctCells at hcount ⊢; omega)
    rw [hhc, hT] at h
    exact h

set_option maxHeartbeats 4000000 in
/-- **`chunk` satisfies `chunkC`.** Every status-0 run of the emitted `chunk` region, whose heap,
sponge and hosted-circuit replies are the ones `ReplyOk` allows and whose calls to `chunk` and
`rec_end` satisfied their contracts, establishes `chunkC`: given what the record's earlier cells
established (`RecSoFar`) and at least one chunk left, the direction's tail from the record's
header cell. -/
theorem chunk_satisfies (H : Hash8) :
    RegionSatisfiesContract recordBook (spongeOf H) (recordContracts H) chunkSrc := by
  unfold chunkSrc
  refine regionSatisfiesContract_regionC _ _ _ _ _ _ _ _ ?_
  refine regionSatisfiesContract_of_carried _ _ _ _ (by decide +kernel) rfl ?_
  intro mem a0 a1 fuelIn x
  sop_bvcgen (kernel)
  change chunkC H mem a0 a1 ((List.range 51).map x) v1376
  have hh1 : [v327, v328, v329, v330] = H [x 11, x 12, x 13, x 14, v54, v55, v58, v59] := by
    simpa [spongeOf] using hhash239
  have hh2 : [v331, v332, v333, v334] = H [v327, v328, v329, v330, v62, v63, v66, v67] := by
    simpa [spongeOf] using hhash240
  exact chunk_post H mem a0 a1 v1376 x v54 v55 v58 v59 v62 v63 v66 v67 rfl rfl rfl rfl w12 hsat12 hin12
    (v135, v136, v137) (v198, v199, v200) (v261, v262, v263) (v324, v325, v326) rfl rfl rfl rfl
    v327 v328 v329 v330 v331 v332 v333 v334 hh1 hh2 htrap1257 v1374 v1375
    (fun h => hcallT1273 h rfl) (fun h => hcallT1274 h rfl)

attribute [local irreducible] RegionSatisfiesContract in
/-- **The record book.** Every status-0 root record of `recordBook` satisfies `rootC`: the secret
in the root advice opens the whole direction from its record pointer (`DirTail`), and the returned
hash record holds the book sponge's hash of the secret's commitment and the final chain digest.
Each record region satisfies its contract (`root_satisfies`, `RecordKdf.kdf_satisfies`,
`start_satisfies`, `chunk_satisfies`, `end_satisfies`); `hanch`, that the book passes
`checkBookAnchors`, is decided by `decide +kernel` on a machine with the memory for compiling
`chunkSrc` (more than 12 GB). -/
theorem recordBook_sound (H : Hash8) (hanch : checkBookAnchors recordBook 0 = true) (mem : Heap)
    (rec : PanZk.Zkvm.SemVmRefine.SRec) (hsem : PanZk.Zkvm.SemVmRefine.BookSem recordBook mem (spongeOf H) rec)
    (hentry : rec.region = 0#64) (hok : rec.status = 0#64) :
    rootC H mem rec.arg0 rec.arg1 rec.carry rec.ret :=
  recordBook_sound_of H hanch (RecordKdf.kdf_satisfies H) (start_satisfies H) (chunk_satisfies H) (end_satisfies H)
    mem rec hsem hentry hok

end PanZk.WitnessedCall.RecordBook

#assert_std_axioms
  PanZk.WitnessedCall.RecordBook.chainChunks_step
  PanZk.WitnessedCall.RecordBook.polyCell_acc
  PanZk.WitnessedCall.RecordBook.typAcc_step
  PanZk.WitnessedCall.RecordBook.chunk_recSoFar
  PanZk.WitnessedCall.RecordBook.chunk_post
  PanZk.WitnessedCall.RecordBook.chunk_satisfies
  PanZk.WitnessedCall.RecordBook.recordBook_sound
