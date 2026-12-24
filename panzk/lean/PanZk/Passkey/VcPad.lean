-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Passkey.VcDecode

/-!
# Gadgets for texts whose lengths stay hidden

A value of a hidden length sits at the right end of a place of a public width, behind a filler of `0`
characters, so that everything after it has a public place too (the *padded* text). The text the issuer signed
is the padded one without its fillers. This module has what a circuit needs to go from one to the other when
the lengths are words of the trace.

* `up`: a set of places, a bit each, moved up by a secret number (`up_sound`). Moving "every place" by `n`
  gives the places from `n` on; moving the places from `s` on by `g` and comparing gives the filler `[s, s + g)`.
* `spread`: such a set as byte masks, without a constraint (`spread_mask`).
* `sel`: one of two streams, byte by byte (`sel_sound`).
* `drop`: a text without the `g` bytes at a public place `s`, for a secret `g` (`drop_sound`).
* `strCheck`: a stream is made of insides of JSON strings: no control byte, no quote that a backslash does not
  take, and no backslash left open where a string's inside ends (`strCheck_sound`).
* `hashText`: SHA-256 of a text of a secret length, its padding checked, and the text with everything after it
  replaced by a constant (`hashText_sound`).
-/

namespace PanZk.Passkey.VcGadgets

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open PanZk.Passkey.Sha256Slab (u wd u_bit u8_toNat andRow_eq)
open PanZk.Passkey.Sha256Words

set_option autoImplicit false

/-! ## Sets of places -/

/-- Whether place `p` is in the set the words of `X` hold, sixty-four places to a word. -/
def bitOf (w : Nat → BitVec 64) (X : Src) (p : Nat) : Bool := (X.val w (p / 64)).getLsbD (p % 64)

theorem bitOf_at (w : Nat → BitVec 64) (X : Src) (j i : Nat) (hi : i < 64) :
    bitOf w X (64 * j + i) = (X.val w j).getLsbD i := by
  rw [bitOf, show (64 * j + i) / 64 = j by omega, show (64 * j + i) % 64 = i by omega]

/-- Word `j` of the set moved up by `2 ^ k`. -/
def upLin (X : Src) (k j : Nat) : SlabLin :=
  if k < 6 then (X.lin j (.sll (UInt8.ofNat (2 ^ k)))).xor
    (if j = 0 then SlabLin.zero else X.lin (j - 1) (.srl (UInt8.ofNat (64 - 2 ^ k))))
  else if j < 2 ^ (k - 6) then SlabLin.zero else X.lin (j - 2 ^ (k - 6)) .id

theorem upLin_bit (X : Src) (k j : Nat) (w : Nat → BitVec 64) (i : Nat) (hi : i < 64) :
    ((upLin X k j).eval w).getLsbD i =
      (decide (2 ^ k ≤ 64 * j + i) && bitOf w X (64 * j + i - 2 ^ k)) := by
  unfold upLin
  by_cases hk : k < 6
  · rw [ite_eq_left hk]
    have hs : 1 ≤ 2 ^ k ∧ 2 ^ k ≤ 32 := by
      obtain h | h | h | h | h | h : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
      all_goals (subst h; decide)
    generalize 2 ^ k = s at hs ⊢
    have e1 : (UInt8.ofNat s).toNat = s := u8_toNat _ (by omega)
    have e2 : (UInt8.ofNat (64 - s)).toNat = 64 - s := u8_toNat _ (by omega)
    rw [eval_xor, BitVec.getLsbD_xor, eval_src _ _ _ _ _ hi]
    simp only [SlabShiftOp.src, e1]
    by_cases hc : s ≤ i
    · have h2 : ((if j = 0 then SlabLin.zero else X.lin (j - 1) (.srl (UInt8.ofNat (64 - s)))).eval w).getLsbD i = false := by
        by_cases h0 : j = 0
        · simp [h0, eval_zero]
        · rw [ite_eq_right h0, eval_src _ _ _ _ _ hi]
          simp only [SlabShiftOp.src, e2]
          rw [ite_eq_right (by omega)]; rfl
      rw [h2, ite_eq_left hc, decide_eq_true (by omega), show 64 * j + i - s = 64 * j + (i - s) by omega,
        bitOf_at _ _ _ _ (by omega)]
      simp
    · rw [ite_eq_right hc]
      by_cases h0 : j = 0
      · subst h0
        rw [ite_eq_left rfl, eval_zero, decide_eq_false (by omega)]; simp
      · rw [ite_eq_right h0, eval_src _ _ _ _ _ hi]
        simp only [SlabShiftOp.src, e2]
        rw [ite_eq_left (by omega), decide_eq_true (by omega),
          show 64 * j + i - s = 64 * (j - 1) + (64 - s + i) by omega, bitOf_at _ _ _ _ (by omega)]
        simp
  · rw [ite_eq_right hk]
    have hs : 2 ^ k = 64 * 2 ^ (k - 6) := by
      rw [show (64 : Nat) = 2 ^ 6 from rfl, ← Nat.pow_add]; congr 1; omega
    rw [hs]
    generalize 2 ^ (k - 6) = s
    by_cases hc : j < s
    · rw [ite_eq_left hc, eval_zero, decide_eq_false (by omega)]; simp
    · rw [ite_eq_right hc, eval_src_id, decide_eq_true (by omega),
        show 64 * j + i - 64 * s = 64 * (j - s) + i by omega, bitOf_at _ _ _ _ hi]
      simp

/-- The set `X` of `64 n` places moved up by the number in word `o`, modulo `2 ^ K`. -/
def up (o n : Nat) : Nat → Src → G Src
  | 0, X => pure X
  | K + 1, X => do
    let b ← words n fun b j => [.row (muxRow (bitMask o K) (upLin X K j) (X.lin j .id) (SlabLin.word (b + j)))]
    up o n K (at' b n)

theorem up_sound {T : Tables} {w : Nat → BitVec 64} (o n : Nat) :
    ∀ (K : Nat) (X : Src), K ≤ 64 → Sound T w (up o n K X) fun Y =>
      ∀ p, p < 64 * n → bitOf w Y p = (decide ((w o).toNat % 2 ^ K ≤ p) && bitOf w X (p - (w o).toNat % 2 ^ K))
  | 0, X, _ => Sound.pure fun p _ => by simp [Nat.mod_one]
  | K + 1, X, hK => by
    refine (words_sound _ _).bind fun b hb => ?_
    refine (up_sound o n K (at' b n) (by omega)).weaken fun Z hZ p hp => ?_
    have hY : ∀ q, q < 64 * n → bitOf w (at' b n) q =
        if (w o).getLsbD K then (decide (2 ^ K ≤ q) && bitOf w X (q - 2 ^ K)) else bitOf w X q := by
      intro q hq
      have hj : q / 64 < n := by omega
      have hi : q % 64 < 64 := Nat.mod_lt _ (by decide)
      have h := muxRow_bit (hb _ hj _ (List.mem_singleton_self _)) (q % 64) hi
      rw [bitMask_bit o K (by omega) w _ hi, eval_word, upLin_bit _ _ _ _ _ hi, eval_src_id,
        show 64 * (q / 64) + q % 64 = q by omega] at h
      rw [bitOf, at'_val _ _ _ _ hj, h]; rfl
    have hs : (w o).toNat % 2 ^ (K + 1) = (w o).toNat % 2 ^ K + if (w o).getLsbD K then 2 ^ K else 0 := by
      rw [Nat.pow_succ, Nat.mod_mul, show (w o).getLsbD K = (w o).toNat.testBit K from rfl,
        Nat.testBit_eq_decide_div_mod_eq]
      have : (w o).toNat / 2 ^ K % 2 = 0 ∨ (w o).toNat / 2 ^ K % 2 = 1 := by omega
      rcases this with h | h <;> simp [h]
    rw [hZ p hp, hs]
    generalize (w o).toNat % 2 ^ K = a
    by_cases ha : a ≤ p
    · rw [hY _ (by omega), decide_eq_true ha, Bool.true_and]
      cases (w o).getLsbD K with
      | false => simp [ha]
      | true =>
        simp only [↓reduceIte]
        rw [show p - a - 2 ^ K = p - (a + 2 ^ K) by omega]
        congr 1
        exact decide_eq_decide.2 (by omega)
    · rw [decide_eq_false ha, decide_eq_false (by omega)]; simp

/-! ## Sets as byte masks -/

/-- Place `p` on every bit of byte `q` of a word. -/
def oneByte (X : Src) (p q : Nat) : SlabLin :=
  X.lin (p / 64) (.rsm ⟨(p % 64 + 1) % 64, by omega⟩ 63 ⟨6, ⟨8 * (3 - q), by omega⟩, 7⟩)

theorem rsm_top (p i : Nat) : (min (i + (63 : Fin 64).val) 63 + (p % 64 + 1) % 64) % 64 = p % 64 := by
  have : (63 : Fin 64).val = 63 := rfl
  omega

theorem oneByte_bit (X : Src) (p q : Nat) (w : Nat → BitVec 64) (b : Nat) (hb : b < 64) :
    ((oneByte X p q).eval w).getLsbD b = (decide (8 * (3 - q) ≤ b ∧ b ≤ 8 * (3 - q) + 7) && bitOf w X p) := by
  rw [oneByte, eval_src _ _ _ _ _ hb]
  have hm : (MaskCode.mk 6 ⟨8 * (3 - q), by omega⟩ 7).bit b = decide (8 * (3 - q) ≤ b ∧ b ≤ 8 * (3 - q) + 7) := by
    simp only [MaskCode.bit, MaskCode.period]
    congr 1; show ((b + 64 - 8 * (3 - q)) % 64 ≤ 7) = _; apply propext; omega
  simp only [SlabShiftOp.src, hm]
  by_cases h : 8 * (3 - q) ≤ b ∧ b ≤ 8 * (3 - q) + 7
  · simp only [h, and_self, decide_true, ↓reduceIte, Option.elim, Bool.true_and, bitOf]
    congr 1; exact rsm_top p b
  · simp [h]

/-- Word `j` of the byte masks of the places `d` further on. -/
def spread (X : Src) (d j : Nat) : SlabLin :=
  ((oneByte X (4 * j + d) 0).xor (oneByte X (4 * j + 1 + d) 1)).xor
    ((oneByte X (4 * j + 2 + d) 2).xor (oneByte X (4 * j + 3 + d) 3))

theorem spread_mask (w : Nat → BitVec 64) (X : Src) (d n : Nat) :
    IsMaskLin w (spread X d) (fun p => bitOf w X (p + d)) n := by
  intro p _ i hi
  have hk : p % 4 < 4 := Nat.mod_lt _ (by decide)
  unfold wbit spread
  simp only [eval_xor, BitVec.getLsbD_xor]
  rw [oneByte_bit _ _ _ _ _ (by omega), oneByte_bit _ _ _ _ _ (by omega), oneByte_bit _ _ _ _ _ (by omega),
    oneByte_bit _ _ _ _ _ (by omega)]
  obtain h | h | h | h : p % 4 = 0 ∨ p % 4 = 1 ∨ p % 4 = 2 ∨ p % 4 = 3 := by omega
  · rw [h, decide_eq_true (by omega), decide_eq_false (by omega), decide_eq_false (by omega), decide_eq_false (by omega),
      show 4 * (p / 4) + d = p + d by omega]; simp
  · rw [h, decide_eq_false (by omega), decide_eq_true (by omega), decide_eq_false (by omega), decide_eq_false (by omega),
      show 4 * (p / 4) + 1 + d = p + d by omega]; simp
  · rw [h, decide_eq_false (by omega), decide_eq_false (by omega), decide_eq_true (by omega), decide_eq_false (by omega),
      show 4 * (p / 4) + 2 + d = p + d by omega]; simp
  · rw [h, decide_eq_false (by omega), decide_eq_false (by omega), decide_eq_false (by omega), decide_eq_true (by omega),
      show 4 * (p / 4) + 3 + d = p + d by omega]; simp

def ones32 : SlabLin := SlabLin.const 0xFFFFFFFF#64

theorem ones32_bit (w : Nat → BitVec 64) (i : Nat) (hi : i < 32) : (ones32.eval w).getLsbD i = true := by
  rw [ones32, eval_const, show (0xFFFFFFFF#64) = BitVec.ofNat 64 (2 ^ 32 - 1) from rfl, BitVec.getLsbD_ofNat,
    Nat.testBit_two_pow_sub_one, decide_eq_true (by omega), decide_eq_true (by omega)]; rfl

/-- The other places. -/
def others (A : Nat → SlabLin) (j : Nat) : SlabLin := (A j).xor ones32

theorem others_mask {w : Nat → BitVec 64} {A : Nat → SlabLin} {act : Nat → Bool} {n : Nat} (h : IsMaskLin w A act n) :
    IsMaskLin w (others A) (fun p => !act p) n := fun p hp i hi => by
  have := h p hp i hi
  unfold wbit at this ⊢
  rw [others, eval_xor, BitVec.getLsbD_xor, this, ones32_bit _ _ (by omega)]; simp

/-! ## One of two streams -/

/-- `Y` where the mask `A` is set, `X` elsewhere. -/
def sel (X Y : Src) (A : Nat → SlabLin) (m : Nat) : G Src := do
  let b ← words m fun b j => [.row (muxRow (A j) (Y.lin j .id) (X.lin j .id) (SlabLin.word (b + j)))]
  pure (at' b m)

theorem B_past (w : Nat → BitVec 64) (b m p : Nat) (hp : 4 * m ≤ p) : B w (at' b m) p = 0 := by
  rw [B, show (at' b m).val w (p / 4) = 0#64 by simp [Src.val, at', show ¬ p / 4 < m by omega]]
  exact beByte_zero _ (Nat.mod_lt _ (by decide))

theorem sel_sound {T : Tables} {w : Nat → BitVec 64} (X Y : Src) (A : Nat → SlabLin) (m : Nat) (act : Nat → Bool)
    (hA : IsMaskLin w A act m) :
    Sound T w (sel X Y A m) fun Z => (∀ p, p < 4 * m → B w Z p = if act p then B w Y p else B w X p) ∧
      ∀ p, 4 * m ≤ p → B w Z p = 0 := by
  refine (words_sound _ _).bind fun b hb => Sound.pure ⟨fun p hp => ?_, fun p hp => B_past w b m p hp⟩
  have hr := hb (p / 4) (by omega) _ (List.mem_singleton_self _)
  have hk4 : p % 4 < 4 := Nat.mod_lt _ (by decide)
  rw [B_at' w b m p hp]
  have bits : ∀ i, i < 8 → wbit (w (b + p / 4)) (p % 4) i =
      if act p then wbit (Y.val w (p / 4)) (p % 4) i else wbit (X.val w (p / 4)) (p % 4) i := by
    intro i hi
    have h := muxRow_bit hr (8 * (3 - p % 4) + i) (by omega)
    have hm := hA p hp i hi
    unfold wbit at hm ⊢
    rw [eval_word, eval_src_id, eval_src_id, hm] at h
    exact h
  cases hact : act p with
  | true => simp only [hact, ↓reduceIte] at bits ⊢; exact beByte_u_congr hk4 hk4 bits
  | false => simp only [hact, Bool.false_eq_true, ↓reduceIte] at bits ⊢; exact beByte_u_congr hk4 hk4 bits

/-- A text without the `g` bytes at `s`. -/
def dropAt (s g : Nat) (f : Nat → UInt8) (p : Nat) : UInt8 := if s ≤ p then f (p + g) else f p

/-- The text `X` without as many bytes as word `g` says, at the place from which on the set `C` holds. -/
def drop (g m K : Nat) (C X : Src) : G Src := do
  let Y ← window g m K X
  sel X Y (spread C 0) m

theorem drop_sound {T : Tables} {w : Nat → BitVec 64} (g m K s : Nat) (C X : Src) (hK : K ≤ 64)
    (hg : (w g).toNat < 2 ^ K) (hC : ∀ p, p < 4 * m → bitOf w C p = decide (s ≤ p)) :
    Sound T w (drop g m K C X) fun Z => (∀ p, p < 4 * m → B w Z p = dropAt s (w g).toNat (B w X) p) ∧
      ∀ p, 4 * m ≤ p → B w Z p = 0 := by
  refine (window_sound g m K X hK).bind fun Y hY => ?_
  refine (sel_sound X Y _ m _ (spread_mask w C 0 m)).weaken fun Z hZ => ⟨fun p hp => ?_, hZ.2⟩
  rw [hZ.1 p hp, Nat.add_zero, hC p hp, hY p hp, Nat.mod_eq_of_lt hg, dropAt]
  by_cases h : s ≤ p <;> simp [h]

/-! ## Sums -/

/-- The sum of two words. -/
def add (a b : Nat) : G Nat := words 1 fun c _ => [.row (addRow1 (sll a 0) (sll b 0) (sll a 1) (sll b 1) c)]

theorem add_sound {T : Tables} {w : Nat → BitVec 64} (a b : Nat) : Sound T w (add a b) fun c => w c = w a + w b := by
  refine (words_sound _ _).weaken fun c hc => ?_
  have h := addRow1_sound (w := w) (by rw [sll_eval _ _ (by decide), sll_eval _ _ (by decide), shl_shl])
    (by rw [sll_eval _ _ (by decide), sll_eval _ _ (by decide), shl_shl]) (hc 0 (by decide) _ (List.mem_singleton_self _))
  rw [sll_eval _ _ (by decide), sll_eval _ _ (by decide)] at h
  simpa using h

/-! ## Insides of strings -/

/-- Bit 7 of byte `p` of the words from `b`. -/
def flag (w : Nat → BitVec 64) (b p : Nat) : Bool := (w (b + p / 4)).getLsbD (8 * (3 - p % 4) + 7)

def tops : SlabLin := SlabLin.const 0x80808080#64

theorem tops_bit (w : Nat → BitVec 64) (q : Nat) (hq : q < 4) : (tops.eval w).getLsbD (8 * q + 7) = true := by
  rw [tops, eval_const]
  obtain h | h | h | h : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
  all_goals (subst h; decide)

/-- Bit 7 of every byte of a word. -/
def top (s : Nat) : SlabLin := topAt s 0 (by decide)

theorem top_bit (s : Nat) (w : Nat → BitVec 64) (q : Nat) (hq : q < 4) :
    ((top s).eval w).getLsbD (8 * q + 7) = (w s).getLsbD (8 * q + 7) := by
  rw [top, topAt_bit _ _ _ _ _ _ hq (by decide)]; simp

/-- Word `j` of the stream from `b`, a byte later. -/
def later (b j : Nat) : SlabLin :=
  (SlabLin.shift (b + j) (.srl32 8)).xor (if j = 0 then SlabLin.zero else SlabLin.shift (b + j - 1) (.sll32 24))

theorem later_top (b : Nat) (w : Nat → BitVec 64) (p : Nat) :
    ((later b (p / 4)).eval w).getLsbD (8 * (3 - p % 4) + 7) = (decide (p ≠ 0) && flag w b (p - 1)) := by
  have hk : p % 4 < 4 := Nat.mod_lt _ (by decide)
  have e8 : (8 : UInt8).toNat = 8 := rfl
  have e24 : (24 : UInt8).toNat = 24 := rfl
  rw [later, eval_xor, BitVec.getLsbD_xor, eval_shift, SlabShiftOp.getLsbD_eval _ _ _ (by omega)]
  simp only [SlabShiftOp.src, e8]
  by_cases h0 : p % 4 = 0
  · rw [ite_eq_right (by omega)]
    by_cases hj : p / 4 = 0
    · have : p = 0 := by omega
      subst this; simp [eval_zero]
    · rw [ite_eq_right hj, eval_shift, SlabShiftOp.getLsbD_eval _ _ _ (by omega)]
      simp only [SlabShiftOp.src, e24]
      rw [ite_eq_left (by omega), decide_eq_true (by omega), flag]
      simp only [Option.elim, Bool.false_xor, Bool.true_and]
      rw [show b + p / 4 - 1 = b + (p - 1) / 4 by omega]
      congr 1; omega
  · have hz : ((if p / 4 = 0 then SlabLin.zero else SlabLin.shift (b + p / 4 - 1) (.sll32 24)).eval w).getLsbD
        (8 * (3 - p % 4) + 7) = false := by
      by_cases hj : p / 4 = 0
      · simp [hj, eval_zero]
      · rw [ite_eq_right hj, eval_shift, SlabShiftOp.getLsbD_eval _ _ _ (by omega)]
        simp only [SlabShiftOp.src, e24]
        rw [ite_eq_right (by omega)]; rfl
    rw [hz, ite_eq_left (by omega), decide_eq_true (by omega), flag]
    simp only [Option.elim, Bool.xor_false, Bool.true_and]
    rw [show (p - 1) / 4 = p / 4 by omega]
    congr 1; omega

/-- Whether each byte of the words from `y` is the ASCII byte `c`: the flags of the words returned. -/
def isByte (y m c : Nat) : G Nat := do
  let k := fun k => SlabLin.const (BitVec.ofNat 64 k)
  let X := at' y m
  let q ← words m fun b j => [.row (addRow1 ((low7 X j).xor (k (c * 0x01010101))) (k (127 * 0x01010101))
    ((low7D X j).xor (k (2 * (c * 0x01010101)))) (k (2 * (127 * 0x01010101))) (b + j))]
  words m fun b j => [.row ⟨(top (q + j)).xor tops, (top (y + j)).xor tops, SlabLin.word (b + j)⟩]

theorem dbl (k : Nat) : (BitVec.ofNat 64 (2 * k)) = (BitVec.ofNat 64 k) <<< 1 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega

theorem low7_top (X : Src) (j : Nat) (w : Nat → BitVec 64) (r : Nat) (hr : r < 4) :
    ((low7 X j).eval w).getLsbD (8 * r + 7) = false := by
  rw [low7_bit _ _ _ _ (by omega), decide_eq_false (by omega), Bool.false_and]

/-- Bit 7 of a byte of the stream says whether the byte is above ASCII. -/
theorem flag_byte (w : Nat → BitVec 64) (y m p : Nat) (hp : p < 4 * m) :
    flag w y p = decide (128 ≤ (B w (at' y m) p).toNat) := by
  have hk : p % 4 < 4 := Nat.mod_lt _ (by decide)
  have h := beByte_u_bit (w (y + p / 4)) (p % 4) 7 hk (by decide)
  rw [← B_at' w y m p hp, wbit] at h
  rw [flag, ← h]
  have hlt := (B w (at' y m) p).toNat_lt
  show (B w (at' y m) p).toNat.testBit 7 = _
  rw [Nat.testBit_eq_decide_div_mod_eq]
  exact decide_eq_decide.2 (by omega)

theorem xor_ne (x c : Nat) : 128 ≤ (x ^^^ c) + 127 ↔ x ≠ c := by
  constructor
  · intro h e; subst e; simp at h
  · intro h
    have : x ^^^ c ≠ 0 := fun e => h (by have := congrArg (· ^^^ c) e; simpa [Nat.xor_assoc] using this)
    omega

theorem isByte_sound {T : Tables} {w : Nat → BitVec 64} (y m c : Nat) (hc : c < 128) :
    Sound T w (isByte y m c) fun b => ∀ p, p < 4 * m → flag w b p = decide ((B w (at' y m) p).toNat = c) := by
  refine (words_sound _ _).bind fun q hq => ?_
  refine (words_sound _ _).weaken fun b hb p hp => ?_
  have hj : p / 4 < m := by omega
  have hk : p % 4 < 4 := Nat.mod_lt _ (by decide)
  have eq' := addRow1_sound (w := w)
    (by simp only [eval_xor, eval_const, low7D_eval, dbl, BitVec.shiftLeft_xor_distrib])
    (by simp only [eval_const]; exact dbl _) (hq _ hj _ (List.mem_singleton_self _))
  simp only [eval_xor, eval_const] at eq'
  have c7 : ∀ r, r < 4 → (BitVec.ofNat 64 (c * 0x01010101)).getLsbD (8 * r + 7) = false := by
    intro r hr
    have h1 := beByte_u_bit (rep (UInt8.ofNat c)) (3 - r) 7 (by omega) (by decide)
    rw [rep_byte _ _ (by omega), wbit, show 8 * (3 - (3 - r)) + 7 = 8 * r + 7 by omega] at h1
    have h2 : (UInt8.ofNat c).toNat = c := u8_toNat _ (by omega)
    rw [show BitVec.ofNat 64 (c * 0x01010101) = rep (UInt8.ofNat c) by rw [rep, h2], ← h1]
    show (UInt8.ofNat c).toNat.testBit 7 = false
    rw [h2]; exact Nat.testBit_lt_two_pow hc
  have sq := lane_add _ _ 127 (by decide) (fun r hr => by rw [BitVec.getLsbD_xor, low7_top _ _ _ _ hr, c7 r hr]; rfl) eq'
    (3 - p % 4) (by omega)
  rw [lane_xor _ _ _ hc (by omega)] at sq
  have hr := congrArg (fun z => BitVec.getLsbD z (8 * (3 - p % 4) + 7)) (andRow_eq (hb _ hj _ (List.mem_singleton_self _)))
  simp only [BitVec.getLsbD_and, eval_xor, BitVec.getLsbD_xor, eval_word] at hr
  rw [top_bit _ _ _ (by omega), top_bit _ _ _ (by omega), tops_bit _ _ (by omega), sq] at hr
  have hy := flag_byte w y m p hp
  rw [flag] at hy
  rw [hy] at hr
  rw [flag, hr]
  by_cases h128 : 128 ≤ (B w (at' y m) p).toNat
  · rw [decide_eq_true h128, decide_eq_false (show ¬ (B w (at' y m) p).toNat = c by omega)]; simp
  · have hx : (B w (at' y m) p).toNat < 128 := by omega
    rw [low7_lane _ w p hx, decide_eq_false h128]
    have := xor_ne (B w (at' y m) p).toNat c
    by_cases he : (B w (at' y m) p).toNat = c
    · rw [decide_eq_false (fun h => this.1 h he), decide_eq_true he]; rfl
    · rw [decide_eq_true (this.2 he), decide_eq_false he]; rfl

/-- The stream in the `m` words from `y` is made of insides of strings, which lie where the set `H` holds. The words returned have bit 7
of a byte set where a backslash is open after it; the prover fills them. -/
def strCheck (y m : Nat) (H : Src) : G Nat := do
  let X := at' y m
  let k := fun k => SlabLin.const (BitVec.ofNat 64 k)
  let a ← words m fun b j => [.row (addRow1 (low7 X j) (k (96 * 0x01010101)) (low7D X j) (k (2 * (96 * 0x01010101))) (b + j))]
  let q ← isByte y m 34
  let s ← isByte y m 92
  let e ← words m fun b j => [.row ⟨SlabLin.word (s + j), (later b j).xor tops, SlabLin.word (b + j)⟩]
  emit ((List.range m).flatMap fun j =>
    [.row ⟨(top (a + j)).xor tops, (top (y + j)).xor tops, SlabLin.zero⟩,
     .row ⟨SlabLin.word (q + j), (later e j).xor tops, SlabLin.zero⟩,
     .row ⟨SlabLin.word (e + j), others (spread H 1) j, SlabLin.zero⟩])
  pure e

/-- What `strCheck` establishes: `st p` says whether a backslash is open before byte `p`. -/
structure Strings (f : Nat → UInt8) (H : Nat → Bool) (n : Nat) (st : Nat → Bool) : Prop where
  start : st 0 = false
  low : ∀ p, p < n → 32 ≤ (f p).toNat
  quote : ∀ p, p < n → (f p).toNat = 34 → st p = true
  next : ∀ p, p < n → st (p + 1) = (decide ((f p).toNat = 92) && !st p)
  stop : ∀ p, p < n → st (p + 1) = true → H (p + 1) = true

theorem strCheck_sound {T : Tables} {w : Nat → BitVec 64} (y m : Nat) (H : Src) :
    Sound T w (strCheck y m H) fun _ => ∃ st, Strings (B w (at' y m)) (bitOf w H) (4 * m) st := by
  refine (words_sound _ _).bind fun a ha => ?_
  refine (isByte_sound y m 34 (by decide)).bind fun q hq => ?_
  refine (isByte_sound y m 92 (by decide)).bind fun s hs => ?_
  refine (words_sound _ _).bind fun e he => ?_
  refine (emit_sound _).bind fun _ hc => Sound.pure ?_
  let st : Nat → Bool := fun p => decide (p ≠ 0) && flag w e (p - 1)
  have row : ∀ {x z r : SlabLin} {p : Nat}, (SlabAndRow.mk x z r).Sat w →
      ((x.eval w).getLsbD (8 * (3 - p % 4) + 7) && (z.eval w).getLsbD (8 * (3 - p % 4) + 7)) =
        (r.eval w).getLsbD (8 * (3 - p % 4) + 7) := by
    intro x z r p h
    have := congrArg (fun z => BitVec.getLsbD z (8 * (3 - p % 4) + 7)) (andRow_eq h)
    simpa only [BitVec.getLsbD_and] using this.symm
  have get := fun (p : Nat) (hp : p < 4 * m) (c : Con) h =>
    hc c (List.mem_flatMap.2 ⟨p / 4, List.mem_range.2 (by omega), h⟩)
  have prev : ∀ b p, (((later b (p / 4)).xor tops).eval w).getLsbD (8 * (3 - p % 4) + 7) =
      !(decide (p ≠ 0) && flag w b (p - 1)) := fun b p => by
    rw [eval_xor, BitVec.getLsbD_xor, later_top, tops_bit _ _ (by omega)]; simp
  refine ⟨st, ⟨by simp [st], fun p hp => ?_, fun p hp h34 => ?_, fun p hp => ?_, fun p hp hst => ?_⟩⟩
  · have hj : p / 4 < m := by omega
    have ea := addRow1_sound (w := w) (low7D_eval (at' y m) (p / 4) w) (by simp only [eval_const]; exact dbl _)
      (ha _ hj _ (List.mem_singleton_self _))
    simp only [eval_const] at ea
    have sa := lane_add _ _ 96 (by decide) (low7_top _ _ _) ea (3 - p % 4) (by omega)
    have h := row (p := p) (get p hp (.row _) List.mem_cons_self)
    rw [eval_xor, eval_xor, BitVec.getLsbD_xor, BitVec.getLsbD_xor, top_bit _ _ _ (by omega), top_bit _ _ _ (by omega),
      tops_bit _ _ (by omega), eval_zero, sa] at h
    have hy := flag_byte w y m p hp
    rw [flag] at hy
    rw [hy] at h
    apply Nat.le_of_not_lt
    intro hlt
    rw [low7_lane _ w p (by omega), decide_eq_false (by omega), decide_eq_false (by omega)] at h
    simp at h
  · have h := row (p := p) (get p hp (.row _) (List.mem_cons_of_mem _ List.mem_cons_self))
    rw [prev, eval_word, eval_zero, BitVec.getLsbD_zero] at h
    have hqp := hq p hp
    rw [flag, h34] at hqp
    rw [hqp] at h
    simp at h
    simp [st, h]
  · have h := row (p := p) (he (p / 4) (by omega) _ (List.mem_singleton_self _))
    rw [prev, eval_word, eval_word] at h
    have hsp := hs p hp
    rw [flag] at hsp
    rw [hsp] at h
    show (decide (p + 1 ≠ 0) && flag w e (p + 1 - 1)) = _
    rw [Nat.add_sub_cancel, flag, ← h]; simp [st]
  · have h := row (p := p) (get p hp (.row _) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    have hm := others_mask (spread_mask w H 1 m) p hp 7 (by decide)
    rw [wbit] at hm
    rw [hm, eval_word, eval_zero, BitVec.getLsbD_zero] at h
    have he1 : flag w e p = true := by simpa [st] using hst
    rw [flag] at he1
    rw [he1] at h
    simpa using h

/-! ## SHA-256 of a text of a secret length -/

/-- Place `p` on bit 7 of byte `q`. -/
def oneTop (X : Src) (p q : Nat) : SlabLin :=
  X.lin (p / 64) (.rsm ⟨(p % 64 + 1) % 64, by omega⟩ 63 ⟨6, ⟨8 * (3 - q) + 7, by omega⟩, 0⟩)

theorem oneTop_bit (X : Src) (p q : Nat) (w : Nat → BitVec 64) (b : Nat) (hb : b < 64) :
    ((oneTop X p q).eval w).getLsbD b = (decide (b = 8 * (3 - q) + 7) && bitOf w X p) := by
  rw [oneTop, eval_src _ _ _ _ _ hb]
  have hm : (MaskCode.mk 6 ⟨8 * (3 - q) + 7, by omega⟩ 0).bit b = decide (b = 8 * (3 - q) + 7) := by
    simp only [MaskCode.bit, MaskCode.period]
    congr 1; show ((b + 64 - (8 * (3 - q) + 7)) % 64 ≤ 0) = _; apply propext; omega
  simp only [SlabShiftOp.src, hm]
  by_cases h : b = 8 * (3 - q) + 7
  · simp only [h, decide_true, ↓reduceIte, Option.elim, Bool.true_and, bitOf]
    congr 1; exact rsm_top p _
  · simp [h]

/-- `0x80` at the first place of an upper set, for byte `q` of word `j`. -/
def mark1 (S : Src) (j q : Nat) : SlabLin :=
  (oneTop S (4 * j + q) q).xor (if 4 * j + q = 0 then SlabLin.zero else oneTop S (4 * j + q - 1) q)

def mark (S : Src) (j : Nat) : SlabLin := ((mark1 S j 0).xor (mark1 S j 1)).xor ((mark1 S j 2).xor (mark1 S j 3))

theorem mark1_bit (S : Src) (w : Nat → BitVec 64) (L n j q b : Nat) (hb : b < 64) (hj : 4 * j + q < 64 * n)
    (hS : ∀ p, p < 64 * n → bitOf w S p = decide (L ≤ p)) :
    ((mark1 S j q).eval w).getLsbD b = (decide (b = 8 * (3 - q) + 7) && decide (4 * j + q = L)) := by
  rw [mark1, eval_xor, BitVec.getLsbD_xor, oneTop_bit _ _ _ _ _ hb, hS _ hj]
  by_cases h0 : 4 * j + q = 0
  · rw [ite_eq_left h0, eval_zero, h0]
    by_cases hL : L = 0
    · subst hL; simp
    · rw [decide_eq_false (show ¬ L ≤ 0 by omega), decide_eq_false (show ¬ 0 = L by omega)]; simp
  · rw [ite_eq_right h0, oneTop_bit _ _ _ _ _ hb, hS _ (by omega)]
    by_cases h1 : 4 * j + q = L
    · rw [decide_eq_true (show L ≤ 4 * j + q by omega), decide_eq_false (show ¬ L ≤ 4 * j + q - 1 by omega), decide_eq_true h1]; simp
    · rw [decide_eq_false h1]
      by_cases h2 : L ≤ 4 * j + q
      · rw [decide_eq_true h2, decide_eq_true (show L ≤ 4 * j + q - 1 by omega)]; simp
      · rw [decide_eq_false h2, decide_eq_false (show ¬ L ≤ 4 * j + q - 1 by omega)]; simp

theorem mark_bit (S : Src) (w : Nat → BitVec 64) (L n p i : Nat) (hi : i < 8) (hp : p < 64 * n)
    (hS : ∀ p, p < 64 * n → bitOf w S p = decide (L ≤ p)) :
    ((mark S (p / 4)).eval w).getLsbD (8 * (3 - p % 4) + i) = (decide (i = 7) && decide (p = L)) := by
  have hk : p % 4 < 4 := Nat.mod_lt _ (by decide)
  unfold mark
  simp only [eval_xor, BitVec.getLsbD_xor]
  rw [mark1_bit S w L n _ 0 _ (by omega) (by omega) hS, mark1_bit S w L n _ 1 _ (by omega) (by omega) hS,
    mark1_bit S w L n _ 2 _ (by omega) (by omega) hS, mark1_bit S w L n _ 3 _ (by omega) (by omega) hS]
  have own : ∀ q, q < 4 → decide (8 * (3 - p % 4) + i = 8 * (3 - q) + 7) = (decide (i = 7) && decide (p % 4 = q)) := by
    intro q hq
    rw [← Bool.decide_and]; exact decide_eq_decide.2 (by omega)
  rw [own 0 (by decide), own 1 (by decide), own 2 (by decide), own 3 (by decide)]
  obtain h | h | h | h : p % 4 = 0 ∨ p % 4 = 1 ∨ p % 4 = 2 ∨ p % 4 = 3 := by omega
  · simp [h, show 4 * (p / 4) = p by omega]
  · simp [h, show 4 * (p / 4) + 1 = p by omega]
  · simp [h, show 4 * (p / 4) + 2 = p by omega]
  · simp [h, show 4 * (p / 4) + 3 = p by omega]

/-- The blocks after the outside ones that a text of `L` bytes takes with its padding. -/
def blocks (L : Nat) : Nat := (L + 8) / 64 + 1

/-- SHA-256 chaining from `hv` over a text whose length is in word `l` and whose padded message is in the `16 K`
words from `M`; word `N` has the length in bits that the padding writes. The result is the digest's words and the text with `c` after
it. -/
def hashText (hv : Nat → Nat) (M K r l N : Nat) (c : UInt8) : G (Nat × Src) := do
  let o ← words K fun b j => [.row (SlabAndRow.eqLin (SlabLin.word (b + j)) (SlabLin.const (BitVec.allOnes 64)))]
  let S ← up l K r (at' o K)
  let X := at' M (16 * K)
  let s ← words K fun b j => [.row (SlabAndRow.eqLin (SlabLin.word (b + j))
    ((S.lin j (.rsm 56 63 fullMask)).xor (if j = 0 then SlabLin.zero else S.lin (j - 1) (.rsm 56 63 fullMask))))]
  let z ← words K fun b j => [.row ⟨SlabLin.word (s + j), SlabLin.word N, SlabLin.word (b + j)⟩]
  emit ((List.range (16 * K)).map fun j =>
    .row ⟨X.lin j .id, spread S 0 j, (mark S j).xor (if j % 16 = 15 then SlabLin.word (z + j / 16) else SlabLin.zero)⟩)
  let Y ← gate X (others (spread S 0)) c (16 * K)
  let e ← hashSel hv M K (s + ·)
  pure (e, Y)

theorem ofNat_byte_bit (n k i : Nat) (hi : i < 8) :
    (UInt8.ofNat (n / 256 ^ k % 256)).toBitVec.getLsbD i = n.testBit (8 * k + i) := by
  show (BitVec.ofNat 8 (n / 256 ^ k % 256)).getLsbD i = _
  rw [BitVec.getLsbD_ofNat, decide_eq_true hi, Bool.true_and, show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul,
    Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and, Nat.testBit_div_two_pow, Nat.add_comm]

theorem hashText_sound {T : Tables} {w : Nat → BitVec 64} (hv : Nat → Nat) (M K r l N : Nat) (c : UInt8) (a L : Nat)
    (H : Vector UInt32 8) (hH : ∀ (i : Nat) (_ : i < 8), u (w (hv i)) = H[i]) (hr : r ≤ 64)
    (hl : (w l).toNat = L) (hLr : L < 2 ^ r) (hK : blocks L ≤ K) (hN : (w N).toNat = 8 * (64 * a + L))
    (h32 : 8 * (64 * a + L) < 2 ^ 32) :
    Sound T w (hashText hv M K r l N c) fun out =>
      (∀ (i : Nat) (_ : i < 8), u (w (out.1 + i)) = (iterW (fun j => u (w (M + j))) (blocks L) H)[i]) ∧
      (∀ p, L ≤ p → p < 64 * blocks L →
        B w (at' M (16 * K)) p = padByte (64 * a + L) (a + blocks L) (64 * a + p)) ∧
      ∀ p, p < 64 * K → B w out.2 p = if p < L then B w (at' M (16 * K)) p else c := by
  refine (words_sound _ _).bind fun o ho => ?_
  refine (up_sound l K r _ hr).bind fun S hS0 => ?_
  have hS : ∀ p, p < 64 * K → bitOf w S p = decide (L ≤ p) := by
    intro p hp
    rw [hS0 p hp, hl, Nat.mod_eq_of_lt hLr]
    by_cases h : L ≤ p
    · have hj : (p - L) / 64 < K := by omega
      have := (eqLin_sat_iff w _ _).1 (ho _ hj _ (List.mem_singleton_self _))
      rw [eval_word, eval_const] at this
      rw [bitOf, at'_val _ _ _ _ hj, this, allOnes_bit _ (Nat.mod_lt _ (by decide))]; simp [h]
    · simp [h]
  refine (words_sound _ _).bind fun s hs => ?_
  refine (words_sound _ _).bind fun z hz => ?_
  refine (emit_sound _).bind fun _ hpad => ?_
  -- the block that is chosen
  have full : ∀ j i, i < 64 → ((S.lin j (.rsm 56 63 fullMask)).eval w).getLsbD i = bitOf w S (64 * j + 55) := by
    intro j i hi
    rw [eval_src _ _ _ _ _ hi, bitOf_at _ _ _ _ (by decide)]
    have hm : fullMask.bit i = true := by
      simp only [fullMask, MaskCode.bit, MaskCode.period]
      exact decide_eq_true (by show (i + 64 - 0) % 64 ≤ 63; omega)
    simp only [SlabShiftOp.src, hm, ↓reduceIte, Option.elim]
    congr 1
    have h1 : (63 : Fin 64).val = 63 := rfl
    have h2 : (56 : Fin 64).val = 56 := rfl
    omega
  have hsel : ∀ j, j < K → w (s + j) = if j = blocks L - 1 then BitVec.allOnes 64 else 0#64 := by
    intro j hj
    have := (eqLin_sat_iff w _ _).1 (hs j hj _ (List.mem_singleton_self _))
    rw [eval_word] at this
    rw [this]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [eval_xor, BitVec.getLsbD_xor, full _ _ hi, hS _ (by omega)]
    have h2 : ((if j = 0 then SlabLin.zero else S.lin (j - 1) (.rsm 56 63 fullMask)).eval w).getLsbD i =
        (decide (j ≠ 0) && decide (L ≤ 64 * (j - 1) + 55)) := by
      by_cases h0 : j = 0
      · simp [h0, eval_zero]
      · rw [ite_eq_right h0, full _ _ hi, hS _ (by omega), decide_eq_true h0]; simp
    rw [h2]
    unfold blocks
    by_cases h : j = (L + 8) / 64 + 1 - 1
    · rw [ite_eq_left h, allOnes_bit i hi, decide_eq_true (by omega)]
      by_cases h0 : j = 0
      · simp [h0]
      · rw [decide_eq_false (show ¬ L ≤ 64 * (j - 1) + 55 by omega)]; simp
    · rw [ite_eq_right h, BitVec.getLsbD_zero]
      by_cases h3 : L ≤ 64 * j + 55
      · rw [decide_eq_true h3, decide_eq_true (show j ≠ 0 by omega), decide_eq_true (show L ≤ 64 * (j - 1) + 55 by omega)]; rfl
      · rw [decide_eq_false h3, decide_eq_false (show ¬ L ≤ 64 * (j - 1) + 55 by omega)]; simp
  have hpb : ∀ p, L ≤ p → p < 64 * blocks L →
      B w (at' M (16 * K)) p = padByte (64 * a + L) (a + blocks L) (64 * a + p) := by
    intro p h1 h2
    have hpK : p < 64 * K := by omega
    have hk4 : p % 4 < 4 := Nat.mod_lt _ (by decide)
    refine beByte_u_eq hk4 fun i hi => ?_
    have hr := congrArg (fun z => BitVec.getLsbD z (8 * (3 - p % 4) + i))
      (andRow_eq (hpad (.row _) (List.mem_map.2 ⟨p / 4, List.mem_range.2 (by omega), rfl⟩)))
    have hm := spread_mask w S 0 (16 * K) p (by omega) i hi
    simp only [wbit, Nat.add_zero, hS p hpK, decide_eq_true h1] at hm
    simp only [BitVec.getLsbD_and, eval_xor, BitVec.getLsbD_xor] at hr
    rw [hm, eval_src_id, Bool.and_true, mark_bit S w L K p i hi hpK hS] at hr
    rw [wbit, ← hr]
    have hz' : ((if p / 4 % 16 = 15 then SlabLin.word (z + p / 4 / 16) else SlabLin.zero).eval w).getLsbD (8 * (3 - p % 4) + i) =
        (decide (p / 4 % 16 = 15 ∧ p / 64 = blocks L - 1) && (w N).getLsbD (8 * (3 - p % 4) + i)) := by
      by_cases h15 : p / 4 % 16 = 15
      · have hj : p / 4 / 16 < K := by omega
        have h3 := andRow_eq (hz _ hj _ (List.mem_singleton_self _))
        rw [eval_word, eval_word, eval_word, hsel _ hj] at h3
        rw [ite_eq_left h15, eval_word, h3, BitVec.getLsbD_and]
        by_cases hb : p / 4 / 16 = blocks L - 1
        · rw [ite_eq_left hb, allOnes_bit _ (by omega), decide_eq_true ⟨h15, by omega⟩]
        · rw [ite_eq_right hb, decide_eq_false (by omega)]; simp
      · rw [ite_eq_right h15, eval_zero, decide_eq_false (by omega)]; simp
    rw [hz']
    unfold padByte
    unfold blocks at h2 ⊢
    by_cases hpL : p = L
    · subst hpL
      rw [ite_eq_left rfl, decide_eq_true rfl,
        decide_eq_false (show ¬ (p / 4 % 16 = 15 ∧ p / 64 = (p + 8) / 64 + 1 - 1) by omega)]
      simp only [Bool.and_true, Bool.false_and, Bool.xor_false]
      obtain h | h | h | h | h | h | h | h :
        i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
      all_goals (subst h; decide)
    · rw [ite_eq_right (by omega), decide_eq_false hpL, Bool.and_false, Bool.false_xor]
      by_cases hend : 64 * a + p < 64 * (a + ((L + 8) / 64 + 1)) - 8
      · rw [ite_eq_left hend, decide_eq_false (by omega)]; simp
      · rw [ite_eq_right hend, ofNat_byte_bit _ _ _ hi]
        by_cases h15 : p / 4 % 16 = 15
        · rw [decide_eq_true ⟨h15, by omega⟩, Bool.true_and]
          show (w N).toNat.testBit _ = _
          rw [hN]; congr 1; omega
        · rw [decide_eq_false (by omega), Bool.false_and]
          symm
          exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h32 (Nat.pow_le_pow_right (by decide) (by omega)))
  refine (gate_sound _ _ c (16 * K) _ (others_mask (spread_mask w S 0 (16 * K)))).bind fun Y hY => ?_
  refine (hashSel_sound hv M K (blocks L - 1) (s + ·) H hH (by unfold blocks at hK ⊢; omega) hsel).bind fun e he => Sound.pure ?_
  refine ⟨fun i hi => ?_, hpb, fun p hp => ?_⟩
  · rw [he i hi]
    congr 2
  · have h1 := hY p (by omega)
    simp only [Nat.add_zero, hS p hp] at h1
    rw [h1]
    by_cases h : p < L
    · simp [h, Nat.not_le.2 h]
    · simp [h, Nat.le_of_not_lt h]

#assert_std_axioms up_sound spread_mask drop_sound strCheck_sound hashText_sound

end PanZk.Passkey.VcGadgets
